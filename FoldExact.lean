module

public import ParentMoves
public import FoldTwo
public import FoldMiddle
public import FoldTop
public import FoldTopTwo
public import FoldTiny
public import FoldWitness
public import FoldLower
public import FoldRestrict

/-!
# Exact bounds for absolute differences and three fixed parents

The parent labels are 0,p,q. Every positive leaf label distinct from p,q
is allowed. The spacing and the order of the two gaps now both matter.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

variable {p q g B : ℕ} {X D : Finset ℕ}

/-- Minimum step size at span three, with reduced middle offset t = 1 or 2. -/
def cost (g t : ℕ) : ℕ :=
  if g = 1 then 4 else if g = 2 then (if t = 1 then 5 else 4)
  else if t = 1 then 9 else 8

private lemma parity (hp : 2 ∣ p) (hq : 2 ∣ q) (hc : Cycle (edge p q) X D) :
    ∃ r, ∀ d ∈ D, d % 2 = r := by
  obtain ⟨r,hr,h,_⟩ := residue (by decide : 0 < 2) hp hq hc
  exact ⟨r,fun d hd => by have := h d hd; omega⟩

theorem upper_one (hg : 0 < g) : Uniform g (3*g) (cost g 1) := by
  intro X D hx f h hf hh
  apply reachable _ hf hh
  intro Y hy E _ hc
  have hY (x : ℕ) (hm : x ∈ Y) := hx x (hy hm)
  by_cases h : ∃ d ∈ E, 6*g ≤ d
  · exact (top_small hg hY hc h).trans (by unfold cost; split_ifs <;> decide)
  have hd (d : ℕ) (hm : d ∈ E) : d < 6*g := Nat.lt_of_not_ge fun he => h ⟨d,hm,he⟩
  by_cases h1 : g = 1
  · subst g
    exact tiny13 hc hY hd
  by_cases h2 : g = 2
  · subst g
    obtain ⟨_,hr⟩ := parity (by decide : 2 ∣ 2) (by decide : 2 ∣ 6) hc
    exact tiny26 hc hY hd hr
  simpa [cost,h1,h2] using middle_one hg hc hd

theorem upper_two (hg : 0 < g) : Uniform (2*g) (3*g) (cost g 2) := by
  intro X D hx f h hf hh
  apply reachable _ hf hh
  intro Y hy E _ hc
  have hY (x : ℕ) (hm : x ∈ Y) := hx x (hy hm)
  by_cases h : ∃ d ∈ E, 5*g ≤ d
  · have h0 : 0 ∉ Y := fun hm => (Nat.lt_irrefl 0) (hY _ hm).1
    exact (top_small_two_of_pos hg hc h0 h).trans (by unfold cost; split_ifs <;> decide)
  have hd (d : ℕ) (hm : d ∈ E) : d < 5*g := Nat.lt_of_not_ge fun he => h ⟨d,hm,he⟩
  by_cases h1 : g = 1
  · subst g
    exact tiny23 hc hY hd
  by_cases h2 : g = 2
  · subst g
    obtain ⟨_,hr⟩ := parity (by decide : 2 ∣ 4) (by decide : 2 ∣ 6) hc
    exact tiny46 hc hY hd hr
  simpa [cost,h1,h2] using middle_two hg hc hd

/-- Optimal budgets for matching missing lengths to the designated leaf labels. -/
theorem exact_iff (hp : 0 < p) (hpq : p < q) :
    Uniform p q B ↔
      (q / p.gcd q = 2 ∧ 2 ≤ B) ∨
      (q / p.gcd q = 3 ∧ cost (p.gcd q) (p / p.gcd q) ≤ B) := by
  let a := p.gcd q
  have ha : 0 < a := Nat.gcd_pos_of_pos_left q hp
  have pm : p / a * a = p := Nat.div_mul_cancel (Nat.gcd_dvd_left p q)
  have qm : q / a * a = q := Nat.div_mul_cancel (Nat.gcd_dvd_right p q)
  have pi : 0 < p / a := Nat.div_gcd_pos_of_pos_left q hp
  have pq : p / a < q / a := (Nat.mul_lt_mul_right ha).mp (by rwa [pm,qm])
  change Uniform p q B ↔ (q/a = 2 ∧ 2 ≤ B) ∨ (q/a = 3 ∧ cost a (p/a) ≤ B)
  constructor
  · intro hu
    rcases (Dichotomy.exact_iff hp hpq).mp (restrict_high hp hpq hu) with h|⟨h,hB⟩
    · exact .inl h
    refine .inr ⟨h,?_⟩
    change q / a = 3 at h
    have hU : Uniform (p/a*a) (3*a) B := by rw [← h,pm,qm]; exact hu
    by_cases h1 : a = 1
    · simpa [cost,h1] using hB
    rcases (show p/a = 1 ∨ p/a = 2 by omega) with ht|ht
    · rw [ht,one_mul] at hU
      by_cases h2 : a = 2
      · rw [h2] at hU
        rw [ht,h2]
        exact bad_lower hU bad5
      simpa [cost,h1,h2,ht] using lower9 (by omega) hU bad9
    · rw [ht] at hU
      by_cases h2 : a = 2
      · rw [ht,h2]; exact hB
      simpa [cost,h1,h2,ht] using lower8 (by omega) hU bad8
  · rintro (⟨h,hB⟩|⟨h,hB⟩)
    · have ht : p/a = 1 := by omega
      rw [← pm, ← qm, h, ht, one_mul]
      exact enlarge hB (uniform_two _)
    · have hU : Uniform (p/a*a) (q/a*a) (cost a (p/a)) := by
        rw [h]
        rcases (show p/a = 1 ∨ p/a = 2 by omega) with ht|ht
        · rw [ht,one_mul]; exact upper_one ha
        · rw [ht]; exact upper_two ha
      rw [pm,qm] at hU
      exact enlarge hB hU

/-- The same budgets count changes of actual parent labels, including ties
when two distinct parents produce the same absolute difference. -/
theorem parent_exact_iff (hp : 0 < p) (hpq : p < q) :
    ParentUniform p q B ↔
      (q / p.gcd q = 2 ∧ 2 ≤ B) ∨
      (q / p.gcd q = 3 ∧ cost (p.gcd q) (p / p.gcd q) ≤ B) := by
  rw [← exact_iff hp hpq]
  refine ⟨project_uniform, fun h => ?_⟩
  have hB : 1 ≤ B := by
    have := (Dichotomy.exact_iff hp hpq).mp (restrict_high hp hpq h)
    omega
  exact (parent_iff hB).mpr h

/-- Removing the condition x > q leaves the threshold for boundedness unchanged. -/
theorem bounded_iff (hp : 0 < p) (hpq : p < q) :
    (∃ B, ParentUniform p q B) ↔ q / p.gcd q ≤ 3 := by
  constructor
  · rintro ⟨B,h⟩
    have := (parent_exact_iff hp hpq).mp h
    omega
  · intro h
    obtain ⟨B,hu⟩ := (Dichotomy.uniform_iff hp hpq).mpr h
    refine ⟨9,(parent_exact_iff hp hpq).mpr ?_⟩
    rcases (Dichotomy.exact_iff hp hpq).mp hu with ⟨h2,_⟩|⟨h3,_⟩
    · exact .inl ⟨h2,by decide⟩
    · exact .inr ⟨h3,by unfold cost; split_ifs <;> decide⟩

#print axioms upper_one
#print axioms upper_two
#print axioms exact_iff
#print axioms parent_exact_iff
#print axioms bounded_iff

end Folded
