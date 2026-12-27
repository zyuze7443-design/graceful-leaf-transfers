module

public import MenuCriterion
public import FoldLower

/-!
# Transport of mixed-label obstructions for arbitrary parent sets

The map sending 3k and 3k ± 1 to gk and gk ± 1 preserves distances from
all parents of the form 3a after sending those parents to ga. It therefore
embeds induced cycles for any finite menu and keeps their number of rows.
-/

@[expose] public section

namespace Menu

open Finset
open Folded (stretch stretch_dist stretch_injective)

variable {g : ℕ} {A : Finset ℕ}

/-- Admissible rows stay positive and avoid the new parents. -/
theorem stretch_row (hg : 3 ≤ g) {x : ℕ} (hx : Row (A.image (3 * ·)) x) :
    Row (A.image (g * ·)) (stretch g x) := by
  constructor
  · apply Nat.pos_of_ne_zero
    intro h
    exact hx.1.ne' (stretch_injective hg (h.trans (by simp [stretch,Folded.digit])))
  · intro hm
    obtain ⟨a,ha,he⟩ := mem_image.mp hm
    apply hx.2
    refine mem_image.mpr ⟨a,ha,stretch_injective hg ?_⟩
    simpa only [show stretch g (3*a) = g*a by simp [stretch,Folded.digit]] using he

/-- The embedding preserves and reflects all incidences. -/
theorem stretch_edge (hg : 3 ≤ g) (x d : ℕ) :
    edge (A.image (3 * ·)) x d ↔ edge (A.image (g * ·)) (stretch g x) (stretch g d) := by
  simp only [edge, exists_mem_image, ← stretch_dist hg, (stretch_injective hg).eq_iff]

/-- A bound at spacing g ≥ 3 implies the same bound at spacing three. -/
theorem stretch_bound {g B : ℕ} {A : Finset ℕ} (hg : 3 ≤ g)
    (h : Bound (edge (A.image (g * ·))) (Row (A.image (g * ·))) B) :
    Bound (edge (A.image (3 * ·))) (Row (A.image (3 * ·))) B := by
  intro X D hx hc
  rw [← card_image_of_injective X (stretch_injective hg)]
  refine h _ (D.image (stretch g)) ?_ (Normalized.map_cycle hc
    (stretch_injective hg).injOn (stretch_injective hg).injOn
    (fun x _ d _ => stretch_edge hg x d))
  rw [forall_mem_image]
  exact fun _ hm => stretch_row hg (hx _ hm)

#print axioms stretch_bound

end Menu
