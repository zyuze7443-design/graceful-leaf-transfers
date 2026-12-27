module

public import Dichotomy

/-!
# Exact optimal move budgets for every fixed triple

Transport the square and eight-cycle obstructions to all multiples of
their offsets. Reflect the eight-cycle when the middle offset is two
thirds of the span. The transport preserves the number of changed rows.
-/

@[expose] public section

namespace Dichotomy

open Finset MatchingBound
open Normalized (edge)

variable {p q B C : ℕ} {R : ℕ → ℕ → Prop} {X D : Finset ℕ}
  {f g : ℕ → ℕ}

private theorem enlarge (h : B ≤ C) (w : Relation.ReflTransGen (Step R X D B) f g) :
    Relation.ReflTransGen (Step R X D C) f g := by
  induction w with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨hs.1,hs.2.1,le_trans hs.2.2 h⟩

/-- A bound uniform for the target offsets must suffice for any embedded
finite incidence graph. The injections only need to work on the specified sets. -/
private theorem transport (hu : Uniform p q B)
    (F G : ℕ → ℕ) (hF : Set.InjOn F ↑X) (hG : Set.InjOn G ↑D)
    (hX : ∀ x ∈ X, q < F x)
    (he : ∀ x ∈ X, ∀ d ∈ D, R x d ↔ edge p q (F x) (G d))
    (hf : Legal R X D f) (hg : Legal R X D g) :
    Relation.ReflTransGen (Step R X D B) f g := by
  classical
  let Y := X.image F
  let E := D.image G
  let Align := fun (u v : ℕ → ℕ) => ∀ x ∈ X, v (F x) = G (u x)
  have hc : X.card = D.card := by rw [← hf.onto, card_image_iff.mpr hf.inj]
  have push (u : ℕ → ℕ) (h : Legal R X D u) :
      ∃ v, Legal (edge p q) Y E v ∧ Align u v := by
    let v := fun y => G (u (Function.invFunOn F ↑X y))
    have hv : Align u v := by
      intro x hx
      unfold v
      rw [hF.leftInvOn_invFunOn hx]
    have im : Y.image v = E := by
      rw [show E = (X.image u).image G by rw [h.onto], show Y = X.image F from rfl,
        image_image, image_image]
      exact image_congr hv
    refine ⟨v,⟨?_,?_,im⟩,hv⟩
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      rw [hv x hx]
      exact (he x hx (u x) (by rw [← h.onto]; exact mem_image_of_mem _ hx)).mp (h.adj x hx)
    · apply card_image_iff.mp
      rw [im, show Y = X.image F from rfl, show E = D.image G from rfl,
        card_image_iff.mpr hG, card_image_iff.mpr hF, hc]
  have pull (v : ℕ → ℕ) (hv : Legal (edge p q) Y E v) :
      ∃ u, Legal R X D u ∧ Align u v := by
    let u := fun x => Function.invFunOn G ↑D (v (F x))
    have sel (x : ℕ) (hx : x ∈ X) : u x ∈ D ∧ G (u x) = v (F x) := by
      have hy : v (F x) ∈ E := by
        rw [← hv.onto]
        exact mem_image_of_mem _ (mem_image_of_mem _ hx)
      exact Function.invFunOn_pos (mem_image.mp hy)
    have hi : Set.InjOn u ↑X := by
      intro x hx y hy h
      apply hF hx hy
      apply hv.inj (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
      rw [← (sel x hx).2, ← (sel y hy).2, h]
    refine ⟨u,⟨?_,hi,?_⟩,fun x hx => (sel x hx).2.symm⟩
    · intro x hx
      apply (he _ hx _ (sel x hx).1).mpr
      rw [(sel x hx).2]
      exact hv.adj _ (mem_image_of_mem _ hx)
    · apply eq_of_subset_of_card_le
      · exact image_subset_iff.mpr (fun x hx => (sel x hx).1)
      · rw [card_image_iff.mpr hi,hc]
  have count {a b u v : ℕ → ℕ} (ha : Legal R X D a) (hb : Legal R X D b)
      (hau : Align a u) (hbv : Align b v) :
      (diff X a b).card ≤ (diff Y u v).card := by
    have hi : Set.InjOn F ↑(diff X a b) := fun _ hx _ hy => hF (mem_filter.mp hx).1 (mem_filter.mp hy).1
    rw [← card_image_iff.mpr hi]
    apply card_le_card
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hxx,hne⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_image_of_mem _ hxx,fun h => hne ?_⟩
    rw [hau x hxx,hbv x hxx] at h
    exact hG (by rw [← ha.onto]; exact mem_image_of_mem _ hxx)
      (by rw [← hb.onto]; exact mem_image_of_mem _ hxx) h
  obtain ⟨u,hu',hal⟩ := push f hf
  obtain ⟨v,hv',hbl⟩ := push g hg
  have path := hu Y E (by simpa only [Y, forall_mem_image] using hX) u v hu' hv'
  clear hv'
  induction path generalizing g with
  | refl =>
    refine .single ⟨hf,hg,le_trans (count hf hg hal hbl) ?_⟩
    simp [diff]
  | @tail i j _ h ih =>
    obtain ⟨a,ha,hai⟩ := pull i h.1
    exact (ih ha hai).tail ⟨ha,hg,le_trans (count ha hg hai hbl) h.2.2⟩

private lemma scale {a x y : ℕ} (ha : 0 < a) :
    edge (a*p) (a*q) (a*x) (a*y) ↔ edge p q x y := by
  simp only [edge, ← Nat.mul_add, Nat.mul_right_inj ha.ne']

private lemma scaled_lower {a t : ℕ} (ha : 0 < a) (hu : Uniform (a*1) (a*t) B)
    (hx : ∀ x ∈ X, t < x)
    (bad : ∃ f g, Legal (SmallMoves.edge t) X D f ∧ Legal (SmallMoves.edge t) X D g ∧
      ¬Relation.ReflTransGen (Step (SmallMoves.edge t) X D C) f g) : C < B := by
  obtain ⟨f,g,hf,hg,hn⟩ := bad
  by_contra h
  apply hn
  apply enlarge (show B ≤ C by omega)
  exact transport hu (a * ·) (a * ·) (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left ha)
    (fun _ _ _ _ => Nat.eq_of_mul_eq_mul_left ha)
    (fun x hxx => (Nat.mul_lt_mul_left ha).mpr (hx x hxx))
    (fun _ _ _ _ => (scale ha).symm) hf hg

private lemma reflected_lower {a : ℕ} (ha : 0 < a) (hu : Uniform (a*2) (a*3) B) : 3 < B := by
  obtain ⟨f,g,hf,hg,hn⟩ := SmallMoves.sharp_three
  by_contra h
  apply hn
  apply enlarge (show B ≤ 3 by omega)
  refine transport hu (fun x => a * (13-x)) (fun y => a * (10-y)) ?_ ?_ ?_ ?_ hf hg
  · intro x hx y hy he
    have := Nat.eq_of_mul_eq_mul_left ha he
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    omega
  · intro x hx y hy he
    have := Nat.eq_of_mul_eq_mul_left ha he
    simp only [mem_coe, mem_insert, mem_singleton] at hx hy
    omega
  · intro x hx
    rw [Nat.mul_lt_mul_left ha]
    simp only [mem_insert, mem_singleton] at hx
    omega
  · intro x hx y hy
    rw [scale ha]
    simp only [mem_insert,mem_singleton] at hx hy
    unfold SmallMoves.edge edge
    omega

/-- Exact legal move budgets for all triples with all leaf labels above the parents. -/
theorem exact_iff (hp : 0 < p) (hpq : p < q) :
    Uniform p q B ↔ (q / p.gcd q = 2 ∧ 2 ≤ B) ∨ (q / p.gcd q = 3 ∧ 4 ≤ B) := by
  have ha := Nat.gcd_pos_of_pos_left q hp
  have h1 := Nat.div_gcd_pos_of_pos_left q hp
  have h2 : p / p.gcd q < q / p.gcd q := by
    rw [← Nat.mul_lt_mul_left ha,
      Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
    exact hpq
  constructor
  · intro hu
    have hs := (uniform_iff hp hpq).mp ⟨B,hu⟩
    have hh : Uniform (p.gcd q * (p / p.gcd q)) (p.gcd q * (q / p.gcd q)) B := by
      rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
      exact hu
    rcases (show q / p.gcd q = 2 ∨ q / p.gcd q = 3 by omega) with h | h
    · rw [h,show p / p.gcd q = 1 by omega] at hh
      exact Or.inl ⟨h,scaled_lower ha hh (by decide) SmallMoves.sharp_two⟩
    · refine Or.inr ⟨h,?_⟩
      rw [h] at hh
      rcases (show p / p.gcd q = 1 ∨ p / p.gcd q = 2 by omega) with he | he
      · rw [he] at hh
        exact scaled_lower ha hh (by decide) SmallMoves.sharp_three
      · rw [he] at hh
        exact reflected_lower ha hh
  · rintro (⟨h,hB⟩ | ⟨h,hB⟩) X D _ u v hu hv
    · exact enlarge hB (Normalized.normalized_reachable_two hp hpq h hu hv)
    · exact enlarge hB (Normalized.normalized_reachable_three hp hpq h hu hv)

#print axioms exact_iff

end Dichotomy
