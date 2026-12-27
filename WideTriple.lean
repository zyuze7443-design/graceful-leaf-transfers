module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# An induced alternating cycle at three fixed offsets

For offsets 0 < p < q with q not dividing 2p or 3p, put B = 2p + n q.
From 0 to B, take the two paths whose steps are (p,p,q,...,q) and
(q,...,q,p,p), respectively. Each path uses n steps of length q.
Relative leaf positions are all their vertices except 0, and relative
missing lengths are all their vertices except B. After translating
both by the same integer greater than q, a leaf x can realize length d
at an allowed parent exactly when x = d, d + p, or d + q.

The alternating order traverses the first path forward and the second
backward. The coordinate lemma separates all potential neighbors
without any coprimality assumption.
-/

@[expose] public section

namespace WideTriple

structure Wide (p q : ℕ) : Prop where
  hp : 0 < p
  hpq : p < q
  h2 : ¬ q ∣ 2 * p
  h3 : ¬ q ∣ 3 * p

variable {p q n i j : ℕ}

/-- The hypotheses on the offsets amount to a normalized span of at least four. -/
theorem wide_iff_span (hp : 0 < p) (hpq : p < q) :
    Wide p q ↔ 4 ≤ q / Nat.gcd p q := by
  have hg := Nat.gcd_pos_of_pos_left q hp
  have hq := Nat.div_gcd_pos_of_pos_right p (Nat.lt_trans hp hpq)
  have hc := (Nat.coprime_div_gcd_div_gcd hg).symm
  have rel (k : ℕ) : q ∣ k * p ↔ q / Nat.gcd p q ∣ k := by
    have he : q / Nat.gcd p q ∣ k * (p / Nat.gcd p q) ↔ q ∣ k * p := by
      rw [← Nat.mul_dvd_mul_iff_right hg, Nat.div_mul_cancel (Nat.gcd_dvd_right p q),
          Nat.mul_assoc, Nat.div_mul_cancel (Nat.gcd_dvd_left p q)]
    exact he.symm.trans ⟨hc.dvd_of_dvd_mul_right, fun h => Nat.dvd_mul_right_of_dvd h _⟩
  constructor
  · intro hw
    have h2 := mt (rel 2).mpr hw.h2
    have h3 := mt (rel 3).mpr hw.h3
    by_contra h
    rcases (show q / Nat.gcd p q = 1 ∨ q / Nat.gcd p q = 2 ∨ q / Nat.gcd p q = 3
      by omega) with h | h | h
    · exact h2 (by rw [h]; decide)
    · exact h2 (by rw [h]; decide)
    · exact h3 (by rw [h]; decide)
  · intro h
    exact ⟨hp, hpq, mt (rel 2).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega)),
      mt (rel 3).mp (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))⟩

def size (n : ℕ) := 2 * n + 3
def nextIndex (n i : ℕ) := if i + 1 < size n then i + 1 else 0
def top (p q n : ℕ) := 2 * p + n * q

def value (p q : ℕ) (u : ℕ × ℕ) := u.1 * p + u.2 * q

def left (n i : ℕ) : ℕ × ℕ :=
  if i = 0 then (1, 0)
  else if i ≤ n + 1 then (2, i-1)
  else if i = n + 2 then (1, n)
  else (0, size n - i)

def right (n j : ℕ) : ℕ × ℕ :=
  if j = 0 then (0, 0)
  else if j = 1 then (1, 0)
  else if j ≤ n + 1 then (2, j-2)
  else if j = n + 2 then (1, n)
  else (0, size n - j)

/-- Relative leaf labels. Add a common shift greater than q to get absolute labels. -/
def leaf (p q n i : ℕ) := value p q (left n i)

/-- Relative missing differences in the cyclic order. -/
def gap (p q n j : ℕ) := value p q (right n j)

def leafSet (p q n : ℕ) := (Finset.range (size n)).image (leaf p q n)
def gapSet (p q n : ℕ) := (Finset.range (size n)).image (gap p q n)

private lemma left_bound (n i : ℕ) : (left n i).1 ≤ 2 := by
  unfold left
  split_ifs <;> simp

private lemma right_bound (n j : ℕ) : (right n j).1 ≤ 2 := by
  unfold right
  split_ifs <;> simp

private lemma no_wrap (hw : Wide p q) {a b c d : ℕ} (hac : a < c) (hc : c ≤ 3)
    (he : a * p + b * q = c * p + d * q) : False := by
  have hdiff : c = a + (c - a) := by omega
  have hmul : c * p = a * p + (c - a) * p := by
    rw [← Nat.add_mul, ← hdiff]
  have hdvd : q ∣ (c - a) * p := by
    apply (Nat.dvd_add_iff_left (Nat.dvd_mul_left q d)).mpr
    rw [show (c - a) * p + d * q = b * q by omega]
    exact Nat.dvd_mul_left q b
  rcases (show c - a = 1 ∨ c - a = 2 ∨ c - a = 3 by omega) with h | h | h
  · rw [h, Nat.one_mul] at hdvd
    exact Nat.not_dvd_of_pos_of_lt hw.hp hw.hpq hdvd
  · exact hw.h2 (h ▸ hdvd)
  · exact hw.h3 (h ▸ hdvd)

private lemma unique (hw : Wide p q) {u v : ℕ × ℕ} (hu : u.1 ≤ 3) (hv : v.1 ≤ 3) :
    value p q u = value p q v ↔ u.1 = v.1 ∧ u.2 = v.2 := by
  unfold value
  constructor
  · intro he
    have hac : u.1 = v.1 := by
      rcases Nat.lt_trichotomy u.1 v.1 with h | h | h
      · exact (no_wrap hw h hv he).elim
      · exact h
      · exact (no_wrap hw h hu he.symm).elim
    rw [hac] at he
    exact ⟨hac, Nat.eq_of_mul_eq_mul_right (Nat.lt_trans hw.hp hw.hpq) (Nat.add_left_cancel he)⟩
  · rintro ⟨h, h'⟩
    rw [h, h']

private lemma neighbor (hw : Wide p q) {u v : ℕ × ℕ} (hu : u.1 ≤ 2) (hv : v.1 ≤ 2) :
    (value p q u = value p q v ∨ value p q u = value p q v + p ∨
      value p q u = value p q v + q) ↔
      (u.1 = v.1 ∧ u.2 = v.2) ∨ (u.1 = v.1+1 ∧ u.2 = v.2) ∨
        (u.1 = v.1 ∧ u.2 = v.2+1) := by
  have ha : value p q v + p = value p q (v.1 + 1, v.2) := by
    simp only [value, Nat.add_mul, Nat.one_mul]
    omega
  have hb : value p q v + q = value p q (v.1, v.2 + 1) := by
    simp only [value, Nat.add_mul, Nat.one_mul]
    omega
  have hu' : u.1 ≤ 3 := by omega
  rw [ha, hb, unique hw hu' (show v.1 ≤ 3 by omega),
      unique hw hu' (show (v.1 + 1, v.2).1 ≤ 3 by change v.1 + 1 ≤ 3; omega),
      unique hw hu' (show (v.1, v.2 + 1).1 ≤ 3 by change v.1 ≤ 3; omega)]

theorem leaf_injOn (hw : Wide p q) (hn : 2 ≤ n) :
    Set.InjOn (leaf p q n) ↑(Finset.range (size n)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, size] at hi hj
  have h := (unique hw (Nat.le_succ_of_le (left_bound n i))
    (Nat.le_succ_of_le (left_bound n j))).mp he
  unfold left size at h
  split_ifs at h <;> simp at h <;> omega

theorem gap_injOn (hw : Wide p q) (hn : 2 ≤ n) :
    Set.InjOn (gap p q n) ↑(Finset.range (size n)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, size] at hi hj
  have h := (unique hw (Nat.le_succ_of_le (right_bound n i))
    (Nat.le_succ_of_le (right_bound n j))).mp he
  unfold right size at h
  split_ifs at h <;> simp at h <;> omega

set_option maxHeartbeats 1500000 in
/-- In cyclic order the allowed incidences are precisely the two consecutive ones. -/
theorem incidence (hw : Wide p q) (hn : 2 ≤ n) (hi : i < size n) (hj : j < size n) :
    (leaf p q n i = gap p q n j ∨ leaf p q n i = gap p q n j + p ∨
     leaf p q n i = gap p q n j + q) ↔ j = i ∨ j = nextIndex n i := by
  unfold leaf gap
  rw [neighbor hw (left_bound n i) (right_bound n j)]
  unfold left right nextIndex
  unfold size at *
  split_ifs <;> simp <;> omega

private lemma val_le {u : ℕ × ℕ} (hu : u.1 ≤ 2) (hv : u.2 ≤ n) :
    value p q u ≤ top p q n :=
  Nat.add_le_add (Nat.mul_le_mul_right p hu) (Nat.mul_le_mul_right q hv)

theorem leaf_bounds (hw : Wide p q) (_hn : 2 ≤ n) (hi : i < size n) :
    0 < leaf p q n i ∧ leaf p q n i ≤ top p q n := by
  constructor
  · by_contra h
    have he : value p q (left n i) = value p q (0, 0) := by
      rw [show value p q (0, 0) = 0 by simp [value]]
      exact Nat.eq_zero_of_not_pos h
    have hu := (unique hw (Nat.le_succ_of_le (left_bound n i))
      (show ((0, 0) : ℕ × ℕ).1 ≤ 3 by decide)).mp he
    unfold left at hu
    unfold size at hi hu
    split_ifs at hu <;> simp at hu; omega
  · apply val_le (left_bound n i)
    unfold left
    unfold size at *
    split_ifs <;> simp <;> omega

theorem gap_bounds (hw : Wide p q) (hn : 2 ≤ n) (_hi : i < size n) :
    gap p q n i < top p q n := by
  have hle : gap p q n i ≤ top p q n := by
    apply val_le (right_bound n i)
    unfold right
    unfold size at *
    split_ifs <;> simp <;> omega
  refine Nat.lt_of_le_of_ne hle ?_
  intro he
  have hu := (unique hw (Nat.le_succ_of_le (right_bound n i))
    (show (2, n).1 ≤ 3 by change 2 ≤ 3; decide)).mp he
  unfold right at hu
  unfold size at _hi hu
  split_ifs at hu <;> simp at hu; omega

theorem leafSet_card (hw : Wide p q) (hn : 2 ≤ n) :
    (leafSet p q n).card = size n := by
  rw [leafSet, Finset.card_image_iff.mpr (leaf_injOn hw hn), Finset.card_range]

theorem gapSet_card (hw : Wide p q) (hn : 2 ≤ n) :
    (gapSet p q n).card = size n := by
  rw [gapSet, Finset.card_image_iff.mpr (gap_injOn hw hn), Finset.card_range]

theorem top_mem (_hw : Wide p q) (_hn : 2 ≤ n) : top p q n ∈ leafSet p q n := by
  refine Finset.mem_image.mpr ⟨n+1, Finset.mem_range.mpr (by unfold size; omega), ?_⟩
  simp [leaf, left, top, value]

/-- The only label-to-length substitution in the movable sets is B to zero. -/
theorem gapSet_eq (hw : Wide p q) (hn : 2 ≤ n) :
    gapSet p q n = insert 0 ((leafSet p q n).erase (top p q n)) := by
  have hsub : gapSet p q n ⊆ insert 0 ((leafSet p q n).erase (top p q n)) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mem_insert]
    by_cases h0 : i = 0
    · left
      simp [h0, gap, right, value]
    right
    refine Finset.mem_erase.mpr ⟨(gap_bounds hw hn hi').ne, ?_⟩
    by_cases h : i ≤ n + 1
    · refine Finset.mem_image.mpr ⟨i-1, Finset.mem_range.mpr (by omega), ?_⟩
      apply congrArg (value p q)
      unfold left right
      split_ifs <;> simp <;> omega
    · refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      apply congrArg (value p q)
      unfold left right
      split_ifs <;> simp <;> omega
  apply Finset.eq_of_subset_of_card_le hsub
  have h := Finset.card_insert_le 0 ((leafSet p q n).erase (top p q n))
  rw [Finset.card_erase_of_mem (top_mem hw hn), leafSet_card hw hn] at h
  rw [gapSet_card hw hn]
  unfold size at *
  omega

#print axioms wide_iff_span
#print axioms incidence
#print axioms leafSet_card
#print axioms gapSet_card
#print axioms gapSet_eq
end WideTriple
