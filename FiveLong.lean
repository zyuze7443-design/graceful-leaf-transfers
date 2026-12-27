module

public import MenuRing

/-!
# Long induced cycles for the offsets 0, 1, 2, 5

The columns run up from 0 to 4m in steps of four, then down from
4m - 2 to 2 in steps of four. The odd row joining d and d + 4 is d + 5.
The even rows 4m and 2 connect the two progressions at their ends.
-/

@[expose] public section

namespace Menu

open Finset

private def fiveCol (m i : ℕ) : ℕ :=
  if i ≤ m then 4*i else 8*m + 2 - 4*i

private def fiveRow (m i : ℕ) : ℕ :=
  if i < m then 4*i + 5 else if i = m then 4*m
  else if i < 2*m then 8*m + 3 - 4*i else 2

private lemma five_col_inj (m : ℕ) : Set.InjOn (fiveCol m) ↑(range (2*m+1)) := by
  intro i hi j hj h
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold fiveCol at h
  split_ifs at h <;> omega

private lemma five_row_inj (m : ℕ) : Set.InjOn (fiveRow m) ↑(range (2*m+1)) := by
  intro i hi j hj h
  have hi' := mem_range.mp hi
  have hj' := mem_range.mp hj
  unfold fiveRow at h
  split_ifs at h <;> omega

private lemma five_incidence {m : ℕ} (hm : 0 < m) (i : ℕ) (hi : i < 2*m+1)
    (j : ℕ) (hj : j < 2*m+1) :
    offset {0,1,2,5} (fiveRow m i) (fiveCol m j) ↔
      j = i ∨ j = (i+1)%(2*m+1) := by
  have mod : (i+1)%(2*m+1) = if i < 2*m then i+1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show i + 1 = 2*m + 1 by omega, Nat.mod_self]
  rw [mod]
  simp only [offset, mem_insert, mem_singleton, or_and_right, exists_or,
    exists_eq_left, Nat.add_zero]
  unfold fiveRow fiveCol
  split_ifs <;> omega

/-- There are induced cycles with 2m + 1 rows for every positive m. -/
theorem five_unbounded (B : ℕ) : ¬ Bound (offset {0,1,2,5}) (fun _ => True) B := by
  intro hb
  have h := ring_bound (by omega) (five_row_inj (B+1)) (five_col_inj (B+1))
    (five_incidence (by omega)) hb
  omega

#print axioms five_unbounded

end Menu
