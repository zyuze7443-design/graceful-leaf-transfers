module

public import MenuRing

/-!
# Long induced cycles for four parent labels

Let 0 < p < r < q and put k = r - p. Two arithmetic progressions of
common difference q, one starting at 0 and one at k, form the sides of
a cycle. They have no cross edges when k and q - k are outside {p,r}.
A row at r joins their lower endpoints, and a column at n*q - p joins
their upper endpoints. There are 2*n + 1 vertices in each part.
-/

@[expose] public section

namespace Menu

open Finset

variable {p r q n i j u v : ℕ}

/-- Split an equality by whether adding an offset crosses a multiple of q. -/
private lemma carry_eq (hu : u < q) (hv : v < 2*q) :
    q*i + u = q*j + v ↔ (i = j ∧ u = v) ∨ (i = j+1 ∧ q+u = v) := by
  constructor
  · intro he
    have lo : j ≤ i := by
      by_contra h
      have := Nat.mul_le_mul_left q (show i+1 ≤ j by omega)
      rw [Nat.mul_succ] at this
      omega
    have hi : i ≤ j+1 := by
      by_contra h
      have := Nat.mul_le_mul_left q (show j+1+1 ≤ i by omega)
      rw [Nat.mul_succ, Nat.mul_succ] at this
      omega
    rcases (show i = j ∨ i = j+1 by omega) with h | h
    · subst i
      omega
    · subst i
      rw [Nat.mul_succ] at he
      omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · rw [Nat.mul_succ, Nat.add_assoc]

private lemma same_position (hu : u < q) (hv : v < q) :
    q*i + u = q*j + v ↔ i = j ∧ u = v := by
  rw [carry_eq hu (by omega)]
  omega

private lemma position_edge (hpr : p < r) (hrq : r < q) (hu : u < q) (hv : v < q) :
    offset {0,p,r,q} (q*i + u) (q*j + v) ↔
      (i = j ∧ (u = v ∨ u = v+p ∨ u = v+r)) ∨
      (i = j+1 ∧ (u = v ∨ q+u = v+p ∨ q+u = v+r)) := by
  simp only [offset, mem_insert, mem_singleton, or_and_right, exists_or, exists_eq_left,
    Nat.add_zero, Nat.add_assoc]
  rw [same_position hu hv, carry_eq hu (by omega), carry_eq hu (by omega), carry_eq hu (by omega)]
  omega

/-- Go up the progression with residue r - p, then down the one with residue 0.
The last row is the lower joining vertex. -/
private def railRow (p r q n i : ℕ) : ℕ :=
  if i < n then q*(i+1) + (r-p)
  else if i = 2*n then q*0 + r
  else q*(2*n-i) + 0

/-- The column at index n is the upper joining vertex. -/
private def railCol (p r q n i : ℕ) : ℕ :=
  if i < n then q*i + (r-p)
  else if i = n then q*(n-1) + (q-p)
  else q*(2*n-i) + 0

private lemma row_injective (hp : 0 < p) (hpr : p < r) (hrq : r < q) :
    Set.InjOn (railRow p r q n) ↑(range (2*n+1)) := by
  intro i hi j hj he
  simp only [mem_coe, mem_range] at hi hj
  unfold railRow at he
  split_ifs at he <;> rw [same_position (by omega) (by omega)] at he <;> omega

private lemma col_injective (hp : 0 < p) (hpr : p < r) (hrq : r < q) :
    Set.InjOn (railCol p r q n) ↑(range (2*n+1)) := by
  intro i hi j hj he
  simp only [mem_coe, mem_range] at hi hj
  unfold railCol at he
  split_ifs at he <;> rw [same_position (by omega) (by omega)] at he <;> omega

private lemma cyclic_index (hi : i < 2*n+1) :
    j = (i+1) % (2*n+1) ↔ j = i+1 ∧ i < 2*n ∨ i = 2*n ∧ j = 0 := by
  by_cases h : i = 2*n
  · rw [h, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

set_option maxHeartbeats 800000 in
private lemma rail_incidence (hp : 0 < p) (hpr : p < r) (hrq : r < q)
    (h₁ : r ≠ 2*p) (h₂ : q+p ≠ 2*r) (hn : 2 ≤ n)
    (hi : i < 2*n+1) (hj : j < 2*n+1) :
    offset {0,p,r,q} (railRow p r q n i) (railCol p r q n j) ↔
      j = i ∨ j = (i+1) % (2*n+1) := by
  rw [cyclic_index hi]
  unfold railRow railCol
  split_ifs <;> rw [position_edge hpr hrq (by omega) (by omega)] <;> omega

/-- The two progressions are separated whenever neither end of the ordered
menu begins a three-term arithmetic progression of consecutive entries. -/
theorem separated_unbounded (hp : 0 < p) (hpr : p < r) (hrq : r < q)
    (h₁ : r ≠ 2*p) (h₂ : q+p ≠ 2*r) (B : ℕ) :
    ¬ Bound (offset {0,p,r,q}) (fun _ => True) B := by
  intro hb
  have h := ring_bound (n := 2*(B+2)+1) (by omega)
    (row_injective hp hpr hrq) (col_injective hp hpr hrq)
    (fun _ hi _ hj => rail_incidence hp hpr hrq h₁ h₂ (by omega) hi hj) hb
  omega

/-- A symmetric four-element menu admits arbitrarily long induced cycles
as soon as the span divided by the common step is at least four. -/
theorem symmetric_unbounded {a q : ℕ} (ha : 0 < a) (haq : a < q)
    (hs : 4 ≤ q / Nat.gcd a q) (B : ℕ) :
    ¬ Bound (offset {0,a,q-a,q}) (fun _ => True) B := by
  have hw := (WideTriple.wide_iff_span ha haq).mpr hs
  have h₁ : 2*a ≠ q := fun h => hw.h2 ⟨1, by omega⟩
  have h₂ : 3*a ≠ q := fun h => hw.h3 ⟨1, by omega⟩
  have h₃ : 3*a ≠ 2*q := fun h => hw.h3 ⟨2, by omega⟩
  by_cases h : a < q-a
  · exact separated_unbounded ha h (by omega) (by omega) (by omega) B
  rw [Finset.insert_comm a (q-a)]
  exact separated_unbounded (by omega) (by omega) haq (by omega) (by omega) B

#print axioms separated_unbounded
#print axioms symmetric_unbounded

end Menu
