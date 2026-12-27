module

public import Folded
public import FoldCard

/-!
# Small columns in the folded three-parent graph

Two distinct incident lengths suffice to restrict the rows at scale one.
At scale two the odd lengths have one extra candidate. They cannot all
occur, since the largest length would force a row of degree three.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

variable {X D : Finset ℕ} {p q r : ℕ}

/-- In a row of degree two, at least one length comes from 0 or p. -/
private lemma short_row (hc : Cycle (edge p q) X D) {x : ℕ} (h : x ∈ X) :
    ∃ d ∈ D, x = d ∨ dist x p = d := by
  obtain ⟨a, b, hab, he⟩ := hc.2.1.1 _ h
  obtain ⟨ha, ha'⟩ := (he a).mpr (.inl rfl)
  obtain ⟨hb, hb'⟩ := (he b).mpr (.inr rfl)
  unfold edge at ha' hb'
  by_cases h' : x = a ∨ dist x p = a
  · exact ⟨a, ha, h'⟩
  · exact ⟨b, hb, by omega⟩

theorem tiny13 (hc : Cycle (edge 1 3) X D) (hx : ∀ x ∈ X, Row 1 3 x)
    (hd : ∀ d ∈ D, d < 6) : X.card ≤ 4 := by
  have hs : X ⊆ ({2, 4, 5, 6} : Finset ℕ) := by
    intro x h
    obtain ⟨d, hd', he⟩ := short_row hc h
    have hr := hx x h
    have hb := hd d hd'
    unfold Row at hr
    unfold dist at he
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hs).trans (by decide)

theorem tiny23 (hc : Cycle (edge 2 3) X D) (hx : ∀ x ∈ X, Row 2 3 x)
    (hd : ∀ d ∈ D, d < 5) : X.card ≤ 4 := by
  have hs : X ⊆ ({1, 4, 5, 6} : Finset ℕ) := by
    intro x h
    obtain ⟨d, hd', he⟩ := short_row hc h
    have hr := hx x h
    have hb := hd d hd'
    unfold Row at hr
    unfold dist at he
    simp only [mem_insert, mem_singleton]
    omega
  exact (card_le_card hs).trans (by decide)

/-- For m above all three parents, the column m can only see rows m,
m+p and m+q. The last row has no second length at most m. Hence m is
itself a row, and at least one of its two shorter lengths must be absent. -/
private lemma missing (hc : Cycle (edge p q) X D) {m : ℕ}
    (hp : 0 < p) (hpq : p < q) (hqm : q < m)
    (hm : m ∈ D) (hmax : ∀ d ∈ D, d ≤ m) :
    ¬ (m - p ∈ D ∧ m - q ∈ D) := by
  have choices (x : ℕ) (hx : x ∈ X) (he : edge p q x m) : x = m ∨ x = m + p := by
    obtain ⟨d, hd, hd'⟩ := short_row hc hx
    have hb := hmax d hd
    simp only [edge, dist] at he hd'
    omega
  obtain ⟨a, b, hab, he⟩ := hc.2.1.2 _ hm
  obtain ⟨ha, ha'⟩ := (he a).mpr (.inl rfl)
  obtain ⟨hb, hb'⟩ := (he b).mpr (.inr rfl)
  have hmX : m ∈ X := by
    rcases choices a ha ha' with h | h
    · exact h ▸ ha
    · have h' : b = m := (choices b hb hb').resolve_right (by omega)
      exact h' ▸ hb
  rintro ⟨hd, hf⟩
  obtain ⟨i, j, _, hit⟩ := hc.2.1.1 _ hmX
  have hm' := (hit m).mp ⟨hm, .inl rfl⟩
  have hd' := (hit (m - p)).mp ⟨hd, .inr (.inl (by unfold dist; omega))⟩
  have hf' := (hit (m - q)).mp ⟨hf, .inr (.inr (by unfold dist; omega))⟩
  omega

private lemma positive_col (hc : Cycle (edge p q) X D) (hx : ∀ x ∈ X, Row p q x)
    (d : ℕ) (h : d ∈ D) : 0 < d := by
  obtain ⟨a, b, _, he⟩ := hc.2.1.2 _ h
  obtain ⟨ha, he'⟩ := (he a).mpr (.inl rfl)
  have hrow := hx a ha
  simp only [edge, dist, Row] at he' hrow
  omega

/-- At scale two, six odd lengths would force both 9 and 5 in row 11. -/
theorem tiny26 (hc : Cycle (edge 2 6) X D) (hx : ∀ x ∈ X, Row 2 6 x)
    (hd : ∀ d ∈ D, d < 12) (hr : ∀ d ∈ D, d % 2 = r) : X.card ≤ 5 := by
  rw [card_eq hc]
  by_cases ho : r = 1
  · have hs : D ⊆ ({1, 3, 5, 7, 9, 11} : Finset ℕ) := by
      intro d h
      have := hd d h
      have hp := hr d h
      simp only [mem_insert, mem_singleton]
      omega
    by_contra h
    have he := eq_of_subset_of_card_le hs (le_trans (show _ ≤ 6 by decide) (by omega))
    exact missing hc (m := 11) (by decide) (by decide) (by decide)
      (by rw [he]; decide) (fun d h => Nat.le_of_lt_succ (hd d h)) (by rw [he]; decide)
  · have hs : D ⊆ ({2, 4, 6, 8, 10} : Finset ℕ) := by
      intro d h
      have := hd d h
      have hp := hr d h
      have hpos := positive_col hc hx d h
      simp only [mem_insert, mem_singleton]
      omega
    exact (card_le_card hs).trans (by decide)

/-- For the reversed gaps, five odd lengths would force both 5 and 3 in row 9. -/
theorem tiny46 (hc : Cycle (edge 4 6) X D) (hx : ∀ x ∈ X, Row 4 6 x)
    (hd : ∀ d ∈ D, d < 10) (hr : ∀ d ∈ D, d % 2 = r) : X.card ≤ 4 := by
  rw [card_eq hc]
  by_cases ho : r = 1
  · have hs : D ⊆ ({1, 3, 5, 7, 9} : Finset ℕ) := by
      intro d h
      have := hd d h
      have hp := hr d h
      simp only [mem_insert, mem_singleton]
      omega
    by_contra h
    have he := eq_of_subset_of_card_le hs (le_trans (show _ ≤ 5 by decide) (by omega))
    exact missing hc (m := 9) (by decide) (by decide) (by decide)
      (by rw [he]; decide) (fun d h => Nat.le_of_lt_succ (hd d h)) (by rw [he]; decide)
  · have hs : D ⊆ ({2, 4, 6, 8} : Finset ℕ) := by
      intro d h
      have := hd d h
      have hp := hr d h
      have hpos := positive_col hc hx d h
      simp only [mem_insert, mem_singleton]
      omega
    exact (card_le_card hs).trans (by decide)

#print axioms tiny13
#print axioms tiny23
#print axioms tiny26
#print axioms tiny46

end Folded
