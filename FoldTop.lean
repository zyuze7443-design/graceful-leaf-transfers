module

public import Folded

/-!
# Induced cycles reaching a large difference

For parent labels 0, g and 3g, start at the greatest difference m.
If m ≥ 6g, the neighbors forced by the degree conditions close up in
one of two hexagons or an octagon before reaching any reflected edges.
-/

@[expose] public section

namespace Folded

open Finset MatchingBound

variable {g x d m : ℕ} {X D : Finset ℕ}

private lemma high_row (hx : 3*g ≤ x) :
    edge g (3*g) x d ↔ x = d ∨ x = d+g ∨ x = d+3*g := by
  unfold edge dist
  omega

private lemma high_col (hx : 0 < x) (hd : 3*g ≤ d) :
    edge g (3*g) x d ↔ x = d ∨ x = d+g ∨ x = d+3*g := by
  unfold edge dist
  omega

private lemma forced {S : Finset ℕ} {P : ℕ → Prop} (a b : ℕ)
    (h : ExactlyTwo (fun y => y ∈ S ∧ P y))
    (cover : ∀ y ∈ S, P y → y = a ∨ y = b) : a ∈ S ∧ b ∈ S := by
  obtain ⟨u, v, huv, h⟩ := h
  obtain ⟨hu, pu⟩ := (h u).mpr (Or.inl rfl)
  obtain ⟨hv, pv⟩ := (h v).mpr (Or.inr rfl)
  rcases cover u hu pu with rfl | rfl <;> rcases cover v hv pv with rfl | rfl <;> grind

private lemma hexagon₁ (hg : 0 < g) (hm : 6*g ≤ m) :
    Regular (edge g (3*g)) {m-g, m, m+g} {m-2*g, m-g, m} := by
  constructor <;> intro y hy <;> simp only [mem_insert, mem_singleton] at hy <;>
    rcases hy with h | h | h <;> subst y
  case' left.inl => refine ⟨m-2*g, m-g, by omega, ?_⟩
  case' left.inr.inl => refine ⟨m-g, m, by omega, ?_⟩
  case' left.inr.inr => refine ⟨m-2*g, m, by omega, ?_⟩
  case' right.inl => refine ⟨m-g, m+g, by omega, ?_⟩
  case' right.inr.inl => refine ⟨m-g, m, by omega, ?_⟩
  case' right.inr.inr => refine ⟨m, m+g, by omega, ?_⟩
  all_goals
    intro z
    simp only [mem_insert, mem_singleton, edge, dist]
    omega

private lemma hexagon₂ (hg : 0 < g) (hm : 6*g ≤ m) :
    Regular (edge g (3*g)) {m-2*g, m, m+g} {m-3*g, m-2*g, m} := by
  constructor <;> intro y hy <;> simp only [mem_insert, mem_singleton] at hy <;>
    rcases hy with h | h | h <;> subst y
  case' left.inl => refine ⟨m-3*g, m-2*g, by omega, ?_⟩
  case' left.inr.inl => refine ⟨m-3*g, m, by omega, ?_⟩
  case' left.inr.inr => refine ⟨m-2*g, m, by omega, ?_⟩
  case' right.inl => refine ⟨m-2*g, m, by omega, ?_⟩
  case' right.inr.inl => refine ⟨m-2*g, m+g, by omega, ?_⟩
  case' right.inr.inr => refine ⟨m, m+g, by omega, ?_⟩
  all_goals
    intro z
    simp only [mem_insert, mem_singleton, edge, dist]
    omega

private lemma octagon (hg : 0 < g) (hm : 6*g ≤ m) :
    Regular (edge g (3*g)) {m-3*g, m-g, m, m+g} {m-4*g, m-3*g, m-2*g, m} := by
  constructor <;> intro y hy <;> simp only [mem_insert, mem_singleton] at hy <;>
    rcases hy with h | h | h | h <;> subst y
  case' left.inl => refine ⟨m-4*g, m-3*g, by omega, ?_⟩
  case' left.inr.inl => refine ⟨m-4*g, m-2*g, by omega, ?_⟩
  case' left.inr.inr.inl => refine ⟨m-3*g, m, by omega, ?_⟩
  case' left.inr.inr.inr => refine ⟨m-2*g, m, by omega, ?_⟩
  case' right.inl => refine ⟨m-3*g, m-g, by omega, ?_⟩
  case' right.inr.inl => refine ⟨m-3*g, m, by omega, ?_⟩
  case' right.inr.inr.inl => refine ⟨m-g, m+g, by omega, ?_⟩
  case' right.inr.inr.inr => refine ⟨m, m+g, by omega, ?_⟩
  all_goals
    intro z
    simp only [mem_insert, mem_singleton, edge, dist]
    omega

private lemma three_rows (u v w : ℕ) : ({u,v,w} : Finset ℕ).card ≤ 3 := by
  have h := card_insert_le u ({v,w} : Finset ℕ)
  have k := card_insert_le v ({w} : Finset ℕ)
  rw [card_singleton] at k
  omega

private lemma four_rows (u v w z : ℕ) : ({u,v,w,z} : Finset ℕ).card ≤ 4 :=
  (card_insert_le _ _).trans (Nat.succ_le_succ (three_rows v w z))

/-- Any induced cycle with some difference at least 6g has at most four rows. -/
theorem top_small (hg : 0 < g) (hr : ∀ x ∈ X, Row g (3*g) x)
    (hc : Cycle (edge g (3*g)) X D) (hd : ∃ d ∈ D, 6*g ≤ d) : X.card ≤ 4 := by
  let m := D.max' hc.1
  have d₀ : m ∈ D := max'_mem _ _
  have dmax : ∀ d ∈ D, d ≤ m := fun _ h => le_max' _ _ h
  obtain ⟨d, hd, hlarge⟩ := hd
  have hm : 6*g ≤ m := hlarge.trans (dmax d hd)
  obtain ⟨rows, cols⟩ := hc.2.1
  -- Above m + g, only one difference could possibly be available.
  have xmax : ∀ x ∈ X, x ≤ m+g := by
    intro x hx
    by_contra h
    obtain ⟨u,v,huv,hpair⟩ := rows x hx
    obtain ⟨hu, eu⟩ := (hpair u).mpr (Or.inl rfl)
    obtain ⟨hv, ev⟩ := (hpair v).mpr (Or.inr rfl)
    rw [high_row (by omega)] at eu ev
    have := dmax u hu
    have := dmax v hv
    omega
  have first : m ∈ X ∧ m+g ∈ X := by
    apply forced _ _ (cols m d₀)
    intro y hy e
    rw [high_col (hr y hy).1 (by omega)] at e
    have := xmax y hy
    omega
  obtain ⟨x₀, xp⟩ := first
  have d₂ : m-2*g ∈ D := by
    refine (forced _ m (rows _ xp) ?_).1
    intro y hy e
    rw [high_row (by omega)] at e
    have := dmax y hy
    omega
  by_cases d₁ : m-g ∈ D
  · have x₁ : m-g ∈ X := by
      refine (forced _ m (cols _ d₁) ?_).1
      intro y hy e
      rw [high_col (hr y hy).1 (by omega)] at e
      have := xmax y hy
      omega
    have h := hc.2.2 _ (by simp [insert_subset_iff, x₁, x₀, xp])
      _ (by simp [insert_subset_iff, d₂, d₁, d₀]) (by simp) (hexagon₁ hg hm)
    rw [← h.1]
    exact (three_rows _ _ _).trans (by decide)
  have d₃ : m-3*g ∈ D := by
    refine (forced _ m (rows _ x₀) ?_).1
    intro y hy e
    rw [high_row (by omega)] at e
    have : y ≠ m-g := by rintro rfl; contradiction
    omega
  by_cases x₂ : m-2*g ∈ X
  · have h := hc.2.2 _ (by simp [insert_subset_iff, x₂, x₀, xp])
      _ (by simp [insert_subset_iff, d₃, d₂, d₀]) (by simp) (hexagon₂ hg hm)
    rw [← h.1]
    exact (three_rows _ _ _).trans (by decide)
  have x₁ : m-g ∈ X := by
    refine (forced _ (m+g) (cols _ d₂) ?_).1
    intro y hy e
    rw [high_col (hr y hy).1 (by omega)] at e
    have : y ≠ m-2*g := by rintro rfl; contradiction
    omega
  have x₃ : m-3*g ∈ X := by
    refine (forced _ m (cols _ d₃) ?_).1
    intro y hy e
    rw [high_col (hr y hy).1 (by omega)] at e
    have : y ≠ m-2*g := by rintro rfl; contradiction
    omega
  have d₄ : m-4*g ∈ D := by
    refine (forced _ (m-2*g) (rows _ x₁) ?_).1
    intro y hy e
    rw [high_row (by omega)] at e
    have : y ≠ m-g := by rintro rfl; contradiction
    omega
  have h := hc.2.2 _ (by simp [insert_subset_iff, x₃, x₁, x₀, xp])
    _ (by simp [insert_subset_iff, d₄, d₃, d₂, d₀]) (by simp) (octagon hg hm)
  rw [← h.1]
  exact four_rows _ _ _ _

#print axioms top_small

end Folded
