module

public import SymmetricFour
public import LongFour
public import FiveLong
public import FourLower
public import MenuSymmetry
public import MenuCriterion
public import FourSmall
public import FourSeven

/-!
# Exact cycle bounds for four offsets

Write the offsets in increasing order as 0, p, r, q. A bounded menu must
have two consecutive equal spacings. After reflection we can assume r = 2p.
The three finite cases, up to scaling, are 0,1,2,3 (budget 2), 0,1,2,4
(budget 4), and 0,2,4,5 (budget 7). The last is the reflection of 0,1,3,5.
-/

@[expose] public section

namespace Menu

open Finset

/-- The bounded cases in the orientation where the first two gaps agree. -/
def Pattern (p r q B : ℕ) : Prop :=
  r = 2*p ∧ ((q = 3*p ∧ 2 ≤ B) ∨ (q = 4*p ∧ 4 ≤ B) ∨ (2*q = 5*p ∧ 7 ≤ B))

variable {p r q B : ℕ}

private lemma raise_budget {A : Finset ℕ} {b : ℕ} (h : Limited A b) (hb : b ≤ B) :
    Limited A B :=
  fun X D hp hc => (h X D hp hc).trans hb

private lemma scale_four (hp : 0 < p) (a b c : ℕ) :
    Limited {0,a*p,b*p,c*p} B ↔ Limited {0,a,b,c} B := by
  simpa only [image_insert, image_singleton, Nat.mul_zero, Nat.mul_comm] using
    (scale_iff (A := {0,a,b,c}) (B := B) hp)

private lemma reflect_four (hp : p ≤ q) (hr : r ≤ q) :
    Limited {0,q-r,q-p,q} B ↔ Limited {0,p,r,q} B := by
  have h : ∀ a ∈ ({0,p,r,q} : Finset ℕ), a ≤ q := by
    simp only [mem_insert, mem_singleton]
    intro a ha
    omega
  have e : ({0,p,r,q} : Finset ℕ).image (q - ·) = {0,q-r,q-p,q} := by
    ext x
    simp only [image_insert,image_singleton,Nat.sub_zero,Nat.sub_self,mem_insert,mem_singleton]
    omega
  rw [← e]
  exact mirror_iff h

private lemma consecutive : Limited {0,1,2,3} B ↔ 2 ≤ B := by
  rw [← show ap 1 3 = {0,1,2,3} by decide]
  exact ⟨ap_le (by decide) (by decide), raise_budget (ap_limited (by decide))⟩

private lemma last_case (hp : 0 < p) (he : 2*q = 5*p) :
    Limited {0,p,2*p,q} B ↔ Limited {0,1,3,5} B := by
  let g := p / 2
  have hg : 0 < g := by unfold g; omega
  have h : Limited {0,2*g,4*g,5*g} B ↔ Limited {0,1,3,5} B := by
    rw [scale_four hg 2 4 5]
    exact reflect_four (p := 1) (r := 3) (q := 5) (by decide) (by decide)
  rw [show 2*g = p by unfold g; omega, show 4*g = 2*p by unfold g; omega,
    show 5*g = q by unfold g; omega] at h
  exact h

private lemma necessary (hp : 0 < p) (hq : r < q) (hr : r = 2*p)
    (h : Limited {0,p,r,q} B) : Pattern p r q B := by
  subst r
  refine ⟨rfl,?_⟩
  by_cases h3 : q = 3*p
  · subst q
    exact .inl ⟨rfl, consecutive.mp ((scale_four hp 1 2 3).mp (by simpa only [one_mul] using h))⟩
  by_cases h4 : q = 4*p
  · subst q
    exact .inr (.inl ⟨rfl, four_le ((scale_four hp 1 2 4).mp (by simpa only [one_mul] using h))⟩)
  by_cases h5 : q = 5*p
  · subst q
    exact (five_unbounded B ((scale_four hp 1 2 5).mp (by simpa only [one_mul] using h))).elim
  by_cases he : 2*q = 5*p
  · exact .inr (.inr ⟨he, seven_le ((last_case hp he).mp h)⟩)
  exact (long_four hp hq h3 h4 h5 he B h).elim

private lemma sufficient
    (hp : 0 < p) (h : Pattern p r q B) : Limited {0,p,r,q} B := by
  obtain ⟨rfl,h⟩ := h
  rcases h with ⟨rfl,hb⟩ | ⟨rfl,hb⟩ | ⟨he,hb⟩
  · simpa only [one_mul] using (scale_four hp 1 2 3).mpr (consecutive.mpr hb)
  · simpa only [one_mul] using (scale_four hp 1 2 4).mpr (raise_budget small_bound hb)
  · exact (last_case hp he).mpr (raise_budget seven_bound hb)

/-- The necessary classification uses only the obstruction families. -/
theorem four_necessary (hp : 0 < p) (hr : p < r) (hq : r < q)
    (h : Limited {0,p,r,q} B) : Pattern p r q B ∨ Pattern (q-r) (q-p) q B := by
  by_cases h₁ : r = 2*p
  · exact .inl (necessary hp hq h₁ h)
  by_cases h₂ : q+p = 2*r
  · have hm := (reflect_four (p := p) (by omega) hq.le).mpr h
    exact .inr (necessary (by omega) (by omega) (by omega) hm)
  exact (separated_unbounded hp hr hq h₁ h₂ B h).elim

/-- Up to reflection, exactly three families have finite cycle bounds.
The inequalities in `Pattern` give the sharp thresholds in each case. -/
theorem four_exact {p r q B : ℕ}
    (hp : 0 < p) (hr : p < r) (hq : r < q) :
    Limited {0,p,r,q} B ↔ Pattern p r q B ∨ Pattern (q-r) (q-p) q B := by
  refine ⟨four_necessary hp hr hq, ?_⟩
  rintro (h | h)
  · exact sufficient hp h
  · exact (reflect_four (by omega) hq.le).mp (sufficient (by omega) h)

/-- The sharp classification of parent reassignment budgets when every
movable leaf is above every parent label. This includes budget zero. -/
theorem four_high_exact
    (hp : 0 < p) (hr : p < r) (hq : r < q) :
    Uniform {0,p,r,q} (High {0,p,r,q}) B ↔
      Pattern p r q B ∨ Pattern (q-r) (q-p) q B := by
  constructor
  · intro h
    exact four_necessary hp hr hq (high_bound_iff.mp (bound_of_uniform h))
  · intro h
    have hb : 1 ≤ B := by unfold Pattern at h; omega
    exact (high_iff hb).mpr ((four_exact hp hr hq).mpr h)

/-- The same thresholds hold for graceful trees with a fixed core. -/
theorem four_tree_exact
    (hp : 0 < p) (hr : p < r) (hq : r < q) :
    TreeUniform {0,p,r,q} (High {0,p,r,q}) B ↔
      Pattern p r q B ∨ Pattern (q-r) (q-p) q B :=
  (tree_iff (fun _ h => h.row)).trans (four_high_exact hp hr hq)

private lemma offset_shift {a x d : ℕ} {A : Finset ℕ} :
    offset (shift a A) (a+x) d ↔ offset A x d := by
  constructor
  · rintro ⟨b,hb,h⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    exact ⟨u,hu,by omega⟩
  · rintro ⟨u,hu,h⟩
    exact ⟨a+u,mem_image_of_mem _ hu,by omega⟩

/-- Translating every parent translates the rows by the same amount and
leaves the columns unchanged. Every incident row is large enough to undo it. -/
theorem shift_iff {A : Finset ℕ} {a : ℕ} : Limited (shift a A) B ↔ Limited A B := by
  constructor
  · intro h X D _ hc
    have hi : Set.InjOn (a + ·) ↑X := fun _ _ _ _ e => Nat.add_left_cancel e
    rw [← card_image_iff.mpr hi]
    exact h _ _ (fun _ _ => trivial) (Normalized.map_cycle hc hi
      Function.injective_id.injOn (fun _ _ _ _ => offset_shift.symm))
  · intro h X D _ hc
    have lower (x : ℕ) (hx : x ∈ X) : a ≤ x := by
      obtain ⟨d,_,_,hd⟩ := hc.2.1.1 x hx
      obtain ⟨_,b,hb,e⟩ := (hd d).mpr (.inl rfl)
      obtain ⟨u,_,rfl⟩ := mem_image.mp hb
      omega
    have hi : Set.InjOn (· - a) ↑X := by
      intro x hx y hy e
      change x - a = y - a at e
      have hl := lower x hx
      have hr := lower y hy
      omega
    rw [← card_image_iff.mpr hi]
    refine h _ _ (fun _ _ => trivial) (Normalized.map_cycle hc hi
      Function.injective_id.injOn ?_)
    intro x hx d _
    change offset (shift a A) x d ↔ offset A (x-a) d
    rw [← offset_shift (a := a) (A := A), Nat.add_sub_of_le (lower x hx)]

/-- Four arbitrary parent labels, with no normalization of the minimum. -/
theorem four_tree_shift_exact {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    TreeUniform {a,b,c,d} (High {a,b,c,d}) B ↔
      Pattern (b-a) (c-a) (d-a) B ∨ Pattern (d-c) (d-b) (d-a) B := by
  have hs : shift a {0,b-a,c-a,d-a} = {a,b,c,d} := by
    simp only [shift,image_insert,image_singleton,Nat.add_zero,
      Nat.add_sub_of_le hab.le,Nat.add_sub_of_le (hab.trans hbc).le,
      Nat.add_sub_of_le ((hab.trans hbc).trans hcd).le]
  have h : Limited {a,b,c,d} B ↔
      Pattern (b-a) (c-a) (d-a) B ∨ Pattern (d-c) (d-b) (d-a) B := by
    rw [← hs, shift_iff, four_exact (by omega) (by omega) (by omega),
      show d-a-(c-a) = d-c by omega, show d-a-(b-a) = d-b by omega]
  constructor
  · intro ht
    have hu := (tree_iff (fun _ h => High.row h)).mp ht
    exact h.mp (high_bound_iff.mp (bound_of_uniform hu))
  · intro hp
    have hb : 1 ≤ B := by unfold Pattern at hp; omega
    exact (high_tree_iff hb).mpr (h.mpr hp)

#print axioms shift_iff
#print axioms four_tree_shift_exact
#print axioms four_necessary
#print axioms four_exact
#print axioms four_high_exact
#print axioms four_tree_exact

end Menu
