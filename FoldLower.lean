module

public import Folded

/-!
# Transporting folded obstructions to every large spacing

The embedding sends 3j to gj and 3j ± 1 to gj ± 1. It preserves absolute
differences measured from parents at multiples of three, with those parents
mapped to the corresponding multiples of g. Thus an obstruction at spacing
three works at every spacing g ≥ 3. The path argument mirrors the finite
transport in Exact, now using the folded incidence relation.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

variable {p q B C : ℕ} {R : ℕ → ℕ → Prop} {X D : Finset ℕ}
  {f g : ℕ → ℕ}

private theorem enlarge (h : B ≤ C) (w : Relation.ReflTransGen (Step R X D B) f g) :
    Relation.ReflTransGen (Step R X D C) f g := by
  induction w with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨hs.1,hs.2.1,le_trans hs.2.2 h⟩

/-- Connectivity on a single image instance suffices to connect the original
matchings. The injections only need to work on the specified sets. -/
private theorem transport
    (F G : ℕ → ℕ) (hF : Set.InjOn F ↑X) (hG : Set.InjOn G ↑D)
    (he : ∀ x ∈ X, ∀ d ∈ D, R x d ↔ edge p q (F x) (G d))
    (hf : Legal R X D f) (hg : Legal R X D g)
    (hu : ∀ u v, Legal (edge p q) (X.image F) (D.image G) u →
      Legal (edge p q) (X.image F) (D.image G) v →
      Relation.ReflTransGen (Step (edge p q) (X.image F) (D.image G) B) u v) :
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
  have path := hu u v hu' hv'
  clear hv'
  induction path generalizing g with
  | refl =>
    refine .single ⟨hf,hg,le_trans (count hf hg hal hbl) ?_⟩
    simp [diff]
  | @tail i j _ h ih =>
    obtain ⟨a,ha,hai⟩ := pull i h.1
    exact (ih ha hai).tail ⟨ha,hg,le_trans (count ha hg hai hbl) h.2.2⟩

def digit (a x : ℕ) :=
  if x % 3 = 0 then 0 else if x % 3 = 1 then 1 else a-1

/-- The embedding of the residue classes 0, 1, -1 modulo 3. -/
def stretch (a x : ℕ) := a * (x / 3) + digit a x

variable {a : ℕ}

private lemma digit_lt (ha : 3 ≤ a) (x : ℕ) : digit a x < a := by
  unfold digit
  split_ifs <;> omega

private lemma stretch_strict (ha : 3 ≤ a) {x y : ℕ} (h : x < y) :
    stretch a x < stretch a y := by
  unfold stretch
  by_cases hq : x / 3 = y / 3
  · rw [hq]
    unfold digit
    split_ifs <;> omega
  · have hl := Nat.mul_le_mul_left a (show x / 3 + 1 ≤ y / 3 by omega)
    rw [Nat.mul_add, Nat.mul_one] at hl
    have := digit_lt ha x
    omega

theorem stretch_injective (ha : 3 ≤ a) : Function.Injective (stretch a) := by
  intro x y e
  rcases Nat.lt_trichotomy x y with h | h | h
  · exact (ne_of_lt (stretch_strict ha h) e).elim
  · exact h
  · exact (ne_of_lt (stretch_strict ha h) e.symm).elim

private lemma stretch_multiple (a k : ℕ) : stretch a (3*k) = a*k := by
  simp [stretch, digit]

private lemma stretch_add (a x k : ℕ) : stretch a (x + 3*k) = stretch a x + a*k := by
  have hq : (x + 3*k) / 3 = x / 3 + k := by omega
  have hr : (x + 3*k) % 3 = x % 3 := by omega
  unfold stretch digit
  rw [hq, hr, Nat.mul_add]
  omega

private lemma stretch_pair {x y k : ℕ} (ha : 3 ≤ a) (h : x + y = 3*k) :
    stretch a x + stretch a y = a*k := by
  unfold stretch digit
  by_cases hz : x % 3 = 0
  · have hq : k = x / 3 + y / 3 := by omega
    rw [ite_eq_left hz, ite_eq_left (show y % 3 = 0 by omega), hq, Nat.mul_add]
    omega
  · have hq : k = x / 3 + y / 3 + 1 := by omega
    rw [hq, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    split_ifs <;> omega

/-- Edge lengths commute with the embedding at centers divisible by three. -/
theorem stretch_dist (ha : 3 ≤ a) (x k : ℕ) :
    stretch a (dist x (3*k)) = dist (stretch a x) (a*k) := by
  rcases le_total x (3*k) with h | h
  · have h' := stretch_pair ha (show x + dist x (3*k) = 3*k by unfold dist; omega)
    unfold dist at *
    omega
  · have h' := stretch_add a (dist x (3*k)) k
    rw [show dist x (3*k) + 3*k = x by unfold dist; omega] at h'
    unfold dist at *
    omega

theorem stretch_edge (ha : 3 ≤ a) (s t x d : ℕ) :
    edge (3*s) (3*t) x d ↔ edge (a*s) (a*t) (stretch a x) (stretch a d) := by
  unfold edge
  rw [← stretch_dist ha x s, ← stretch_dist ha x t]
  simp only [(stretch_injective ha).eq_iff]

theorem stretch_rows (ha : 3 ≤ a) {s t : ℕ} (hX : ∀ x ∈ X, Row (3*s) (3*t) x) :
    ∀ x ∈ X.image (stretch a), Row (a*s) (a*t) x := by
  rw [forall_mem_image]
  intro x hx
  obtain ⟨h0,h1,h2⟩ := hX _ hx
  have h := stretch_strict ha h0
  unfold Row
  rw [← stretch_multiple a s, ← stretch_multiple a t]
  exact ⟨lt_of_le_of_lt (Nat.zero_le _) h, fun h' => h1 (stretch_injective ha h'),
    fun h' => h2 (stretch_injective ha h')⟩

/-- A budget on the larger spacing transfers to the original instance. -/
theorem stretch_uniform (ha : 3 ≤ a) {s t : ℕ} (hu : Uniform (a*s) (a*t) B) :
    Uniform (3*s) (3*t) B := by
  intro Y E hY u v hU hV
  exact transport (stretch a) (stretch a) (stretch_injective ha).injOn
    (stretch_injective ha).injOn (fun _ _ _ _ => stretch_edge ha s t _ _) hU hV
    (hu _ _ (stretch_rows ha hY))

/-- Stretching preserves an obstruction on the two specified finite sets. -/
theorem stretch_bad {a s t k : ℕ} {X D : Finset ℕ}
    (ha : 3 ≤ a) (h : Bad (3*s) (3*t) k X D) :
    Bad (a*s) (a*t) k (X.image (stretch a)) (D.image (stretch a)) := by
  obtain ⟨hX,u,v,hU,hV,hno⟩ := h
  refine ⟨stretch_rows ha hX, ?_⟩
  by_contra hn
  apply hno
  refine transport (stretch a) (stretch a) (stretch_injective ha).injOn
    (stretch_injective ha).injOn (fun _ _ _ _ => stretch_edge ha s t _ _) hU hV ?_
  intro i j hi hj
  exact Classical.byContradiction fun h' => hn ⟨i,j,hi,hj,h'⟩

private theorem bad_lower {k : ℕ} (hu : Uniform p q B) (hw : Bad p q k X D) : k ≤ B := by
  obtain ⟨hx,u,v,hU,hV,hno⟩ := hw
  by_contra h
  exact hno (enlarge (by omega) (hu _ _ hx _ _ hU hV))

theorem lower9 {g : ℕ} (hg : 3 ≤ g) (hu : Uniform g (3*g) B)
    (hw : Bad 3 9 9 {17,1,2,16,19,13,4,14,20} {17,8,2,7,16,10,4,5,11}) : 9 ≤ B := by
  apply bad_lower _ hw
  exact stretch_uniform (s := 1) (t := 3) hg (by simpa [Nat.mul_comm] using hu)

theorem lower8 {g : ℕ} (hg : 3 ≤ g) (hu : Uniform (2*g) (3*g) B)
    (hw : Bad 6 9 8 {1,2,10,11,13,14,19,20} {1,2,7,8,10,11,13,14}) : 8 ≤ B := by
  apply bad_lower _ hw
  exact stretch_uniform (s := 2) (t := 3) hg (by simpa [Nat.mul_comm] using hu)

#print axioms stretch_uniform
#print axioms stretch_bad
#print axioms lower9
#print axioms lower8

end Folded
