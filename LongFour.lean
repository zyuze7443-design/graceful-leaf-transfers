module

public import MenuRing

/-!
# Long induced cycles with offsets 0, p, 2p, q

Two paths from 0 to 3p+nq have steps (p,2p,q,...,q) and (q,...,q,p,2p).
Use all their vertices except 0 as rows, and all except the common terminal
point as columns. A row is adjacent to precisely the two columns next to
it in the cyclic order. The coordinate calculation excludes extra edges.
-/

@[expose] public section

namespace Menu

namespace LongFour

private structure Sep (p q : ℕ) : Prop where
  hp : 0 < p
  hpq : 2*p < q
  h3 : q ≠ 3*p
  h4 : q ≠ 4*p
  h5 : q ≠ 5*p
  h52 : 2*q ≠ 5*p

variable {p q n i j : ℕ}

private def count (n : ℕ) := 2*n + 3

private def value (p q : ℕ) (u : ℕ × ℕ) := u.1 * p + u.2 * q

private def row (n i : ℕ) : ℕ × ℕ :=
  if i = 0 then (1, 0)
  else if i ≤ n+1 then (3, i-1)
  else if i = n+2 then (1, n)
  else (0, count n - i)

private def col (n j : ℕ) : ℕ × ℕ :=
  if j = 0 then (0, 0)
  else if j = 1 then (1, 0)
  else if j ≤ n+1 then (3, j-2)
  else if j = n+2 then (1, n)
  else (0, count n - j)

private def X (p q n i : ℕ) := value p q (row n i)
private def D (p q n j : ℕ) := value p q (col n j)

private lemma row_le (n i : ℕ) : (row n i).1 ≤ 3 := by
  unfold row
  split_ifs <;> simp

private lemma col_le (n j : ℕ) : (col n j).1 ≤ 3 := by
  unfold col
  split_ifs <;> simp

/-- A nonzero difference of at most five p-steps cannot be a multiple of q. -/
private lemma separate (h : Sep p q) {a b c d : ℕ} (hac : a < c) (hc : c ≤ 5)
    (he : a*p + b*q = c*p + d*q) : False := by
  obtain ⟨hp, hpq, h3, h4, h5, h52⟩ := h
  have heq : (c-a)*p = (b-d)*q := by
    rw [Nat.sub_mul, Nat.sub_mul]
    omega
  have hpos := Nat.mul_pos (show 0 < c-a by omega) hp
  have hup := Nat.mul_le_mul_right p (show c-a ≤ 5 by omega)
  have hz : b-d < 3 := by
    by_contra hn
    have := Nat.mul_le_mul_right q (show 3 ≤ b-d by omega)
    omega
  rcases (show b-d = 1 ∨ b-d = 2 by
    by_cases he0 : b-d = 0
    · rw [he0, Nat.zero_mul] at heq
      omega
    omega) with e | e <;> rw [e] at heq <;>
    rcases (show c-a = 1 ∨ c-a = 2 ∨ c-a = 3 ∨ c-a = 4 ∨ c-a = 5 by omega)
      with e' | e' | e' | e' | e' <;> rw [e'] at heq <;> omega

private lemma coords (h : Sep p q) {u v : ℕ × ℕ} (hu : u.1 ≤ 5) (hv : v.1 ≤ 5) :
    value p q u = value p q v ↔ u.1 = v.1 ∧ u.2 = v.2 := by
  unfold value
  constructor
  · intro he
    have h₁ : u.1 = v.1 := by
      rcases Nat.lt_trichotomy u.1 v.1 with lt | eq | gt
      · exact (separate h lt hv he).elim
      · exact eq
      · exact (separate h gt hu he.symm).elim
    rw [h₁] at he
    exact ⟨h₁, Nat.eq_of_mul_eq_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le _) h.hpq)
      (Nat.add_left_cancel he)⟩
  · rintro ⟨h, h'⟩
    rw [h, h']

private lemma adjacency (h : Sep p q) {u v : ℕ × ℕ} (hu : u.1 ≤ 3) (hv : v.1 ≤ 3) :
    offset {0,p,2*p,q} (value p q u) (value p q v) ↔
      (u.1 = v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1+1 ∧ u.2 = v.2) ∨
      (u.1 = v.1+2 ∧ u.2 = v.2) ∨ (u.1 = v.1 ∧ u.2 = v.2+1) := by
  have ha : value p q v + p = value p q (v.1+1, v.2) := by
    simp only [value, Nat.add_mul, Nat.one_mul]
    omega
  have hb : value p q v + 2*p = value p q (v.1+2, v.2) := by
    simp only [value, Nat.add_mul]
    omega
  have hc : value p q v + q = value p q (v.1, v.2+1) := by
    simp only [value, Nat.add_mul, Nat.one_mul]
    omega
  have hu' : u.1 ≤ 5 := by omega
  simp only [offset, Finset.mem_insert, Finset.mem_singleton, or_and_right, exists_or,
    exists_eq_left, Nat.add_zero]
  rw [ha, hb, hc, coords h hu' (show v.1 ≤ 5 by omega),
    coords h hu' (show (v.1+1, v.2).1 ≤ 5 by change v.1+1 ≤ 5; omega),
    coords h hu' (show (v.1+2, v.2).1 ≤ 5 by change v.1+2 ≤ 5; omega),
    coords h hu' (show (v.1, v.2+1).1 ≤ 5 by change v.1 ≤ 5; omega)]

private lemma injX (h : Sep p q) (hn : 2 ≤ n) :
    Set.InjOn (X p q n) ↑(Finset.range (count n)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, count] at hi hj
  have h' := (coords h (show (row n i).1 ≤ 5 by have := row_le n i; omega)
    (show (row n j).1 ≤ 5 by have := row_le n j; omega)).mp he
  unfold row count at h'
  split_ifs at h' <;> simp at h' <;> omega

private lemma injD (h : Sep p q) (hn : 2 ≤ n) :
    Set.InjOn (D p q n) ↑(Finset.range (count n)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, count] at hi hj
  have h' := (coords h (show (col n i).1 ≤ 5 by have := col_le n i; omega)
    (show (col n j).1 ≤ 5 by have := col_le n j; omega)).mp he
  unfold col count at h'
  split_ifs at h' <;> simp at h' <;> omega

set_option maxHeartbeats 1500000 in
private lemma ring_edges (h : Sep p q) (hn : 2 ≤ n) (hi : i < count n) (hj : j < count n) :
    offset {0,p,2*p,q} (X p q n i) (D p q n j) ↔ j = i ∨ j = (i+1) % count n := by
  have he : (i+1) % count n = if i+1 < count n then i+1 else 0 := by
    split
    · exact Nat.mod_eq_of_lt (by assumption)
    · rw [show i+1 = count n by omega, Nat.mod_self]
  unfold X D
  rw [he, adjacency h (row_le n i) (col_le n j)]
  unfold row col
  unfold count at *
  split_ifs <;> simp <;> omega

end LongFour

open LongFour

/-- The four-parent menu admits arbitrarily long induced alternating cycles. -/
theorem long_four {p q : ℕ} (hp : 0 < p) (hpq : 2*p < q)
    (h3 : q ≠ 3*p) (h4 : q ≠ 4*p) (h5 : q ≠ 5*p) (h52 : 2*q ≠ 5*p)
    (B : ℕ) : ¬ Bound (offset {0,p,2*p,q}) (fun _ => True) B := by
  intro hb
  have h : Sep p q := ⟨hp, hpq, h3, h4, h5, h52⟩
  have hn : 2 ≤ B+2 := by omega
  have hlen := ring_bound (show 2 ≤ count (B+2) by unfold count; omega)
    (injX h hn) (injD h hn) (fun _ hi _ hj => ring_edges h hn hi hj) hb
  unfold count at hlen
  omega

#print axioms long_four

end Menu
