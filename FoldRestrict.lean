module

public import Folded

/-!
# Lower bounds by restriction

Above the largest parent, absolute differences and ordinary subtraction give
the same incidence graph. This embeds every one-sided obstruction into the
model where movable leaf labels may lie on either side of a parent.
-/

@[expose] public section

namespace Folded

open MatchingBound Relation

variable {p q B C k : ℕ} {X D : Finset ℕ}

private lemma legal_high_iff (hpq : p < q) (hx : ∀ x ∈ X, q < x) (f : ℕ → ℕ) :
    Legal (edge p q) X D f ↔ Legal (Normalized.edge p q) X D f := by
  have he (x : ℕ) (hm : x ∈ X) : edge p q x (f x) ↔ Normalized.edge p q x (f x) := by
    have := hx x hm
    unfold edge dist Normalized.edge
    omega
  exact ⟨fun h => ⟨fun x hm => (he x hm).mp (h.adj x hm), h.inj, h.onto⟩,
    fun h => ⟨fun x hm => (he x hm).mpr (h.adj x hm), h.inj, h.onto⟩⟩

/-- Any budget working on all eligible rows also works above the parents. -/
theorem restrict_high (hp : 0 < p) (hpq : p < q) (h : Uniform p q B) :
    Dichotomy.Uniform p q B := by
  intro X D hx f g hf hg
  have hr (x : ℕ) (hm : x ∈ X) : Row p q x := by
    have := hx x hm
    unfold Row
    omega
  have leg := legal_high_iff (D := D) hpq hx
  have path := h X D hr f g ((leg f).mpr hf) ((leg g).mpr hg)
  clear hg
  induction path with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨(leg _).mp hs.1, (leg _).mp hs.2.1, hs.2.2⟩

/-- Increasing the allowed number of changes cannot destroy a path. -/
theorem enlarge (hBC : B ≤ C) (hu : Uniform p q B) : Uniform p q C := by
  intro X D hx f g hf hg
  have path := hu X D hx f g hf hg
  clear hg
  induction path with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨hs.1, hs.2.1, hs.2.2.trans hBC⟩

/-- A disconnected instance at budget k - 1 forces every uniform budget to be at least k. -/
theorem bad_lower (hu : Uniform p q B) (hbad : Bad p q k X D) : k ≤ B := by
  obtain ⟨hx, f, g, hf, hg, hn⟩ := hbad
  by_contra h
  exact hn (enlarge (show B ≤ k - 1 by omega) hu X D hx f g hf hg)

#print axioms restrict_high
#print axioms enlarge
#print axioms bad_lower

end Folded
