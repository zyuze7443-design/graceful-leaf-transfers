module

public import CycleHall

/-!
# The move budget forced by a single induced cycle

Two perfect matchings on a cycle either agree everywhere or differ on every
row. If the budget is smaller than the number of rows, no path can change
even one row. A pair of disjoint matchings therefore witnesses disconnection.
-/

@[expose] public section

namespace MatchingBound

open Finset

variable {R : ℕ → ℕ → Prop} {X D : Finset ℕ} {f g : ℕ → ℕ} {B : ℕ}

private lemma two_of_subset {P Q : ℕ → Prop} (hp : ExactlyTwo P)
    (hs : ∀ z, Q z → P z) {u v : ℕ} (huv : u ≠ v) (hu : Q u) (hv : Q v) :
    ExactlyTwo Q := by
  obtain ⟨a, b, _, h⟩ := hp
  refine ⟨u, v, huv, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · have := (h u).mp (hs u hu)
    have := (h v).mp (hs v hv)
    have := (h z).mp (hs z hz)
    omega
  · rintro (rfl | rfl)
    · exact hu
    · exact hv

/-- On a cycle any nonempty disagreement set is the whole row set. -/
theorem Cycle.diff_eq (hc : Cycle R X D) (hf : Legal R X D f) (hg : Legal R X D g)
    (hne : (diff X f g).Nonempty) : diff X f g = X := by
  classical
  -- Delete from D the columns covered by edges common to both matchings.
  let E := D.filter fun d => ¬ ∃ i ∈ X, f i = d ∧ g i = d
  have hY : diff X f g ⊆ X := filter_subset _ _
  have hE : E ⊆ D := filter_subset _ _
  have hrow (x : ℕ) (hx : x ∈ diff X f g) : f x ∈ E ∧ g x ∈ E := by
    obtain ⟨hm, hn⟩ := mem_filter.mp hx
    constructor
    · refine mem_filter.mpr ⟨by rw [← hf.onto]; exact mem_image_of_mem _ hm, ?_⟩
      rintro ⟨i, hi, he, he'⟩
      have : i = x := hf.inj hi hm he
      exact hn (by subst i; exact he'.symm)
    · refine mem_filter.mpr ⟨by rw [← hg.onto]; exact mem_image_of_mem _ hm, ?_⟩
      rintro ⟨i, hi, he, he'⟩
      have : i = x := hg.inj hi hm he'
      exact hn (by subst i; exact he)
  obtain ⟨i, hi⟩ := hne
  refine (hc.2.2 _ hY E hE ⟨f i, (hrow i hi).1⟩ ?_).1
  constructor
  · intro x hx
    exact two_of_subset (hc.2.1.1 x (hY hx)) (fun _ h => ⟨hE h.1, h.2⟩)
      (mem_filter.mp hx).2 ⟨(hrow x hx).1, hf.adj x (hY hx)⟩
      ⟨(hrow x hx).2, hg.adj x (hY hx)⟩
  · intro d hd
    obtain ⟨hm, hn⟩ := mem_filter.mp hd
    obtain ⟨u, hu, he⟩ := mem_image.mp (show d ∈ X.image f by rw [hf.onto]; exact hm)
    obtain ⟨v, hv, he'⟩ := mem_image.mp (show d ∈ X.image g by rw [hg.onto]; exact hm)
    have huv : u ≠ v := fun h => hn ⟨u, hu, he, h.symm ▸ he'⟩
    refine two_of_subset (hc.2.1.2 d hm) (fun _ h => ⟨hY h.1, h.2⟩) huv ?_ ?_
    · exact ⟨mem_filter.mpr ⟨hu, fun h => hn ⟨u, hu, he, h.symm.trans he⟩⟩, he ▸ hf.adj _ hu⟩
    · exact ⟨mem_filter.mpr ⟨hv, fun h => hn ⟨v, hv, h.trans he', he'⟩⟩, he' ▸ hg.adj _ hv⟩

theorem Cycle.eqOn_or_disjoint (hc : Cycle R X D) (hf : Legal R X D f) (hg : Legal R X D g) :
    Set.EqOn f g ↑X ∨ ∀ x ∈ X, f x ≠ g x := by
  by_cases hne : (diff X f g).Nonempty
  · right
    intro x hx
    exact (mem_filter.mp (show x ∈ diff X f g by rw [hc.diff_eq hf hg hne]; exact hx)).2
  · exact Or.inl fun x hx => by_contra fun hn => hne ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩

/-- A path below the size of the cycle preserves the matching on its rows.
Functions may still differ outside the row set. -/
theorem Cycle.path_eqOn (hc : Cycle R X D) (hb : B < X.card)
    (path : Relation.ReflTransGen (Step R X D B) f g) : Set.EqOn f g ↑X := by
  induction path with
  | refl => exact fun _ _ => rfl
  | tail _ hs ih =>
    intro x hx
    apply (ih hx).trans
    by_contra hn
    exact hb.not_ge ((hc.diff_eq hs.1 hs.2.1 ⟨x, mem_filter.mpr ⟨hx, hn⟩⟩) ▸ hs.2.2)

/-- A budget below the number of rows disconnects every induced cycle. -/
theorem cycle_bad (hc : Cycle R X D) (hb : B < X.card) :
    ∃ f g, Legal R X D f ∧ Legal R X D g ∧ ¬ Relation.ReflTransGen (Step R X D B) f g := by
  obtain ⟨f, g, hf, hg, hn⟩ := cycle_pair hc
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.zero_le B |>.trans_lt hb)
  exact ⟨f, g, hf, hg, fun path => hn x hx (hc.path_eqOn hb path hx)⟩

#print axioms Cycle.eqOn_or_disjoint
#print axioms Cycle.path_eqOn
#print axioms cycle_bad

end MatchingBound
