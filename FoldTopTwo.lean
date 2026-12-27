module

public import Folded

/-!
# Large differences for the folded offsets 0, 2g, 3g

If the largest difference M is at least 5g, the top of an induced cycle
forces a hexagon or an octagon. The zero row is excluded: at equality
it would be an additional neighbor of the difference M - 2g.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

private lemma mate {P : ℕ → Prop} (h : ExactlyTwo P) (x : ℕ) :
    ∃ y, P y ∧ y ≠ x := by
  obtain ⟨a, b, hab, he⟩ := h
  by_cases ha : a = x
  · exact ⟨b, (he b).mpr (.inr rfl), ha ▸ hab.symm⟩
  · exact ⟨a, (he a).mpr (.inl rfl), ha⟩

private lemma hexA {g m : ℕ} (hg : 0 < g) (hm : 5*g ≤ m) :
    Regular (edge (2*g) (3*g)) {m, m+2*g, m+g} {m, m-g, m-2*g} := by
  constructor
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h <;> subst x
    · refine ⟨m, m-2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m-g, m-2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h | h <;> subst d
    · refine ⟨m, m+2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m+2*g, m+g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m+g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega

private lemma hexB {g m : ℕ} (hg : 0 < g) (hm : 5*g ≤ m) :
    Regular (edge (2*g) (3*g)) {m, m+2*g, m-g} {m, m-g, m-3*g} := by
  constructor
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h <;> subst x
    · refine ⟨m, m-3*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m-g, m-3*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h | h <;> subst d
    · refine ⟨m, m+2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m+2*g, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega

private lemma oct {g m : ℕ} (hg : 0 < g) (hm : 5*g ≤ m) :
    Regular (edge (2*g) (3*g)) {m, m+2*g, m-g, m-2*g} {m, m-g, m-2*g, m-4*g} := by
  constructor
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with h | h | h | h <;> subst x
    · refine ⟨m, m-2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m-g, m-4*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m-2*g, m-4*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
  · intro d hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with h | h | h | h <;> subst d
    · refine ⟨m, m+2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m+2*g, m-g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m, m-2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega
    · refine ⟨m-g, m-2*g, by omega, fun z => ?_⟩
      simp only [mem_insert, mem_singleton, edge, dist]
      omega

/-- The largest difference forces a small cycle when the zero row is absent. -/
theorem top_small_two_of_pos {g : ℕ} {X D : Finset ℕ} (hg : 0 < g)
    (hc : MatchingBound.Cycle (edge (2*g) (3*g)) X D) (hzero : 0 ∉ X)
    (hd : ∃ d ∈ D, 5*g ≤ d) : X.card ≤ 4 := by
  obtain ⟨m, dm, hmax⟩ := D.exists_max_image id hc.1
  change ∀ d ∈ D, d ≤ m at hmax
  obtain ⟨d, hd, hl⟩ := hd
  have hm := le_trans hl (hmax d hd)
  have hi (x : ℕ) (hx : x ∈ X) : x < m + 3*g := by
    obtain ⟨z, ⟨hz, he⟩, hne⟩ := mate (hc.2.1.1 _ hx) m
    have := hmax _ hz
    unfold edge dist at he
    omega
  have xm : m ∈ X := by
    obtain ⟨x, ⟨hx, he⟩, hne⟩ := mate (hc.2.1.2 _ dm) (m+2*g)
    have := hi _ hx
    unfold edge dist at he
    rwa [show m = x by omega]
  have xp : m+2*g ∈ X := by
    obtain ⟨x, ⟨hx, he⟩, hne⟩ := mate (hc.2.1.2 _ dm) m
    have := hi _ hx
    unfold edge dist at he
    rwa [show m+2*g = x by omega]
  have d1 : m-g ∈ D := by
    obtain ⟨z, ⟨hz, he⟩, hne⟩ := mate (hc.2.1.1 _ xp) m
    have := hmax _ hz
    unfold edge dist at he
    rwa [show m-g = z by omega]
  by_cases x1 : m+g ∈ X
  · have d2 : m-2*g ∈ D := by
      obtain ⟨z, ⟨hz, he⟩, hne⟩ := mate (hc.2.1.1 _ x1) (m-g)
      have := hmax _ hz
      unfold edge dist at he
      rwa [show m-2*g = z by omega]
    have eq := hc.2.2 _ (by simp [insert_subset_iff, xm, xp, x1]) _
      (by simp [insert_subset_iff, dm, d1, d2]) (by simp) (hexA hg hm)
    rw [← eq.1]
    have hA := card_insert_le m ({m+2*g, m+g} : Finset ℕ)
    have hB := card_insert_le (m+2*g) ({m+g} : Finset ℕ)
    rw [card_singleton] at hB
    omega
  have xn : m-g ∈ X := by
    obtain ⟨x, ⟨hx, he⟩, hne⟩ := mate (hc.2.1.2 _ d1) (m+2*g)
    have : x ≠ m+g := fun e => x1 (e ▸ hx)
    unfold edge dist at he
    rwa [show m-g = x by omega]
  by_cases d3 : m-3*g ∈ D
  · have eq := hc.2.2 _ (by simp [insert_subset_iff, xm, xp, xn]) _
      (by simp [insert_subset_iff, dm, d1, d3]) (by simp) (hexB hg hm)
    rw [← eq.1]
    have hA := card_insert_le m ({m+2*g, m-g} : Finset ℕ)
    have hB := card_insert_le (m+2*g) ({m-g} : Finset ℕ)
    rw [card_singleton] at hB
    omega
  have d2 : m-2*g ∈ D := by
    obtain ⟨z, ⟨hz, he⟩, hne⟩ := mate (hc.2.1.1 _ xm) m
    have : z ≠ m-3*g := fun e => d3 (e ▸ hz)
    unfold edge dist at he
    rwa [show m-2*g = z by omega]
  have xn2 : m-2*g ∈ X := by
    obtain ⟨x, ⟨hx, he⟩, hne⟩ := mate (hc.2.1.2 _ d2) m
    have h1 : x ≠ m+g := fun e => x1 (e ▸ hx)
    have h0 : x ≠ 0 := fun e => hzero (e ▸ hx)
    unfold edge dist at he
    rwa [show m-2*g = x by omega]
  have d4 : m-4*g ∈ D := by
    obtain ⟨z, ⟨hz, he⟩, hne⟩ := mate (hc.2.1.1 _ xn) (m-g)
    have : z ≠ m-3*g := fun e => d3 (e ▸ hz)
    unfold edge dist at he
    rwa [show m-4*g = z by omega]
  have eq := hc.2.2 _ (by simp [insert_subset_iff, xm, xp, xn, xn2]) _
    (by simp [insert_subset_iff, dm, d1, d2, d4]) (by simp) (oct hg hm)
  rw [← eq.1]
  have hA := card_insert_le m ({m+2*g, m-g, m-2*g} : Finset ℕ)
  have hB := card_insert_le (m+2*g) ({m-g, m-2*g} : Finset ℕ)
  have hC := card_insert_le (m-g) ({m-2*g} : Finset ℕ)
  rw [card_singleton] at hC
  omega

#print axioms top_small_two_of_pos

end Folded
