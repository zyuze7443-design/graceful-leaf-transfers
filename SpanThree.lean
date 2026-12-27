module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# The assignment graph for three fixed parent labels 0, 1, 3

When every movable leaf has label x > 3, a difference d is available exactly when
x - d is 0, 1 or 3 (ordinary integer subtraction). Left and right vertices are
distinct copies of the naturals. The graph has edges x = d, d + 1, d + 3.

A chordless cycle is a nonempty induced 2-regular subgraph with no smaller such
subgraph. This encodes connectedness without choosing a traversal. Translation
of both parts by the same amount preserves all edges.
-/

@[expose] public section

namespace SpanThree

/-- Exactly two out of three possible neighbors occur. -/
abbrev two (P Q R : Prop) : Prop :=
  (P ∧ Q ∧ ¬R) ∨ (P ∧ ¬Q ∧ R) ∨ (¬P ∧ Q ∧ R)

/-- Left vertices X are leaf labels and right vertices D are differences.
The guards exclude negative right vertices, even when using natural subtraction. -/
abbrev regular (X D : Finset ℕ) : Prop :=
  (∀ x ∈ X, two (x ∈ D) (1 ≤ x ∧ x - 1 ∈ D) (3 ≤ x ∧ x - 3 ∈ D)) ∧
  (∀ d ∈ D, two (d ∈ X) (d + 1 ∈ X) (d + 3 ∈ X))

/-- A pair of vertex sets inducing a single cycle, with no chord. -/
abbrev cycle (X D : Finset ℕ) : Prop :=
  D.Nonempty ∧ regular X D ∧
  ∀ Y ∈ X.powerset, ∀ E ∈ D.powerset, E.Nonempty → regular Y E → Y = X ∧ E = D

private lemma contains_cycle {X D Y E : Finset ℕ} (h : cycle X D)
    (hY : Y ⊆ X) (hE : E ⊆ D) (hne : E.Nonempty) (hreg : regular Y E) :
    X = Y ∧ D = E := by
  obtain ⟨rfl, rfl⟩ := h.2.2 Y (Finset.mem_powerset.mpr hY) E (Finset.mem_powerset.mpr hE) hne hreg
  exact ⟨rfl, rfl⟩

/-- The three possible induced cycles after translating the least difference to 0. -/
theorem classify_normalized {X D : Finset ℕ} (h : cycle X D) (d0 : 0 ∈ D) :
    (X = {1,3,4} ∧ D = {0,1,3}) ∨ (X = {1,2,3} ∧ D = {0,1,2}) ∨
    (X = {1,3,4,5} ∧ D = {0,1,2,4}) := by
  obtain ⟨left, right⟩ := h.2.1
  have x0 : 0 ∉ X := by
    intro hx
    simpa [two] using left 0 hx
  have hx := right 0 d0
  simp [two, x0] at hx
  obtain ⟨x1, x3⟩ := hx
  have d1 := left 1 x1
  simp [two, d0] at d1
  have choice := left 3 x3
  simp [two, d0] at choice
  rcases choice with ⟨d3, nd2⟩ | ⟨nd3, d2⟩
  · have nx2 : 2 ∉ X := by
      intro hx
      simpa [two, nd2] using left 2 hx
    have x4 := right 1 d1
    simp [two, x1, nx2] at x4
    left
    exact contains_cycle h (by simp [Finset.insert_subset_iff, x1, x3, x4])
      (by simp [Finset.insert_subset_iff, d0, d1, d3]) (by decide) (by decide)
  right
  by_cases x2 : 2 ∈ X
  · left
    exact contains_cycle h (by simp [Finset.insert_subset_iff, x1, x2, x3])
      (by simp [Finset.insert_subset_iff, d0, d1, d2]) (by decide) (by decide)
  right
  have x4 := right 1 d1
  simp [two, x1, x2] at x4
  have x5 := right 2 d2
  simp [two, x2, x3] at x5
  have d4 := left 4 x4
  simp [two, nd3, d1] at d4
  exact contains_cycle h (by simp [Finset.insert_subset_iff, x1, x3, x4, x5])
      (by simp [Finset.insert_subset_iff, d0, d1, d2, d4])
    (by decide) (by decide)

/-- Translate either part of the graph to the right by t. -/
def shift (t : ℕ) (S : Finset ℕ) := S.image (t + ·)

private lemma mem_shift (t x : ℕ) (S : Finset ℕ) : (t + x ∈ shift t S) ↔ x ∈ S := by
  simp [shift]

private lemma all_shift (t : ℕ) (S : Finset ℕ) (P : ℕ → Prop) :
    (∀ x ∈ shift t S, P x) ↔ ∀ x ∈ S, P (t + x) := by
  simp only [shift, Finset.forall_mem_image]

private lemma regular_shift (t : ℕ) (X D : Finset ℕ) :
    regular (shift t X) (shift t D) ↔ regular X D := by
  have guard (x k : ℕ) :
      (k ≤ t + x ∧ t + x - k ∈ shift t D) ↔ (k ≤ x ∧ x - k ∈ D) := by
    by_cases h : k ≤ x
    · rw [show t + x - k = t + (x - k) by omega, mem_shift]
      simp [h, show k ≤ t + x by omega]
    · constructor
      · rintro ⟨h₁, h₂⟩
        obtain ⟨y, _, he⟩ := Finset.mem_image.mp h₂
        omega
      · rintro ⟨h₁, _⟩
        omega
  unfold regular
  rw [all_shift, all_shift]
  simp only [guard, Nat.add_assoc, mem_shift]

private lemma unshift (t : ℕ) (S : Finset ℕ) :
    (shift t S).image (· - t) = S := by
  simp [shift, Finset.image_image, Function.comp_def]

private lemma normalize {t : ℕ} {X D : Finset ℕ} (h : cycle (shift t X) (shift t D)) :
    cycle X D := by
  obtain ⟨_, hd⟩ := h.1
  obtain ⟨d, hd, _⟩ := Finset.mem_image.mp hd
  refine ⟨⟨d, hd⟩, (regular_shift t X D).mp h.2.1, ?_⟩
  intro Y hY E hE hne hreg
  obtain ⟨e, he⟩ := hne
  obtain ⟨hX, hD⟩ := contains_cycle h
    (show shift t Y ⊆ shift t X from Finset.image_mono (t + ·) (Finset.mem_powerset.mp hY))
    (show shift t E ⊆ shift t D from Finset.image_mono (t + ·) (Finset.mem_powerset.mp hE))
    ⟨t + e, (mem_shift t e E).mpr he⟩ ((regular_shift t Y E).mpr hreg)
  exact ⟨by rw [← unshift t Y, ← hX, unshift], by rw [← unshift t E, ← hD, unshift]⟩

private lemma shift_back (t : ℕ) (S : Finset ℕ) (h : ∀ v ∈ S, t ≤ v) :
    shift t (S.image (· - t)) = S := by
  ext x
  constructor
  · intro hx
    obtain ⟨_, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    rwa [Nat.add_sub_of_le (h v hv)]
  · intro hx
    exact Finset.mem_image.mpr ⟨x - t, Finset.mem_image.mpr ⟨x, hx, rfl⟩,
      Nat.add_sub_of_le (h x hx)⟩

/-- All cycles, with no normalization or size assumptions on either part. -/
theorem classify {X D : Finset ℕ} (h : cycle X D) :
    ∃ t, (X = shift t {1,3,4} ∧ D = shift t {0,1,3}) ∨
         (X = shift t {1,2,3} ∧ D = shift t {0,1,2}) ∨
         (X = shift t {1,3,4,5} ∧ D = shift t {0,1,2,4}) := by
  obtain ⟨t, ht, hmin⟩ := D.exists_min_image id h.1
  change ∀ d ∈ D, t ≤ d at hmin
  have hlow (x : ℕ) (hx : x ∈ X) : t ≤ x := by
    rcases h.2.1.1 x hx with ⟨hd, _, _⟩ | ⟨hd, _, _⟩ | ⟨_, ⟨_, hd⟩, _⟩
    · exact hmin x hd
    · exact hmin x hd
    · exact le_trans (hmin _ hd) (Nat.sub_le x 1)
  have hX := shift_back t X hlow
  have hD := shift_back t D hmin
  have hn : cycle (X.image (· - t)) (D.image (· - t)) := by
    apply normalize (t := t)
    rwa [hX, hD]
  have h0 : 0 ∈ D.image (· - t) := Finset.mem_image.mpr ⟨t, ht, Nat.sub_self t⟩
  refine ⟨t, ?_⟩
  rcases classify_normalized hn h0 with ⟨hx, hd⟩ | ⟨hx, hd⟩ | ⟨hx, hd⟩
  · exact Or.inl ⟨by rw [← hX, hx], by rw [← hD, hd]⟩
  · exact Or.inr (Or.inl ⟨by rw [← hX, hx], by rw [← hD, hd]⟩)
  · exact Or.inr (Or.inr ⟨by rw [← hX, hx], by rw [← hD, hd]⟩)

/-- Every chordless cycle has length six or eight. In particular a flip on
such a cycle affects at most four leaves. -/
theorem size_bound {X D : Finset ℕ} (h : cycle X D) :
    (X.card = 3 ∧ D.card = 3) ∨ (X.card = 4 ∧ D.card = 4) := by
  have card (t : ℕ) (S : Finset ℕ) : (shift t S).card = S.card :=
    Finset.card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)
  obtain ⟨t, hc⟩ := classify h
  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [card, card] <;> decide

set_option maxHeartbeats 1500000 in
/-- The bound is attained with all leaf labels strictly above 3. -/
theorem eight_cycle : cycle {5,7,8,9} {4,5,6,8} := by
  refine ⟨by decide, by decide, ?_⟩
  decide +kernel

#print axioms classify
#print axioms size_bound
#print axioms eight_cycle

end SpanThree

/-! ## Consecutive parents 0, 1, 2

The same minimal 2-regular criterion now gives a single possible shape.
-/
namespace SpanTwo

open SpanThree

/-- Left and right degree constraints for x = d, d + 1, d + 2. -/
abbrev regular (X D : Finset ℕ) : Prop :=
  (∀ x ∈ X, two (x ∈ D) (1 ≤ x ∧ x - 1 ∈ D) (2 ≤ x ∧ x - 2 ∈ D)) ∧
  (∀ d ∈ D, two (d ∈ X) (d + 1 ∈ X) (d + 2 ∈ X))

/-- One nonempty chordless cycle. -/
abbrev cycle (X D : Finset ℕ) : Prop :=
  D.Nonempty ∧ regular X D ∧
  ∀ Y ∈ X.powerset, ∀ E ∈ D.powerset, E.Nonempty → regular Y E → Y = X ∧ E = D

private lemma square (t : ℕ) : regular {t + 1, t + 2} {t, t + 1} := by
  constructor <;> intro x hx <;>
    simp only [two, Finset.mem_insert, Finset.mem_singleton] at hx ⊢ <;> omega

/-- The least difference forces a square, which uses both neighbors of
each of its four vertices and therefore exhausts the cycle. -/
theorem classify {X D : Finset ℕ} (h : cycle X D) :
    ∃ t, X = {t + 1, t + 2} ∧ D = {t, t + 1} := by
  obtain ⟨t, ht, hmin⟩ := D.exists_min_image id h.1
  change ∀ d ∈ D, t ≤ d at hmin
  have lower (x k : ℕ) (hlt : x < t + k) : ¬(k ≤ x ∧ x - k ∈ D) := by
    rintro ⟨hk, hd⟩
    have := hmin _ hd
    omega
  have x0 : t ∉ X := by
    intro hx
    have hl1 := lower t 1 (by omega)
    have hl2 := lower t 2 (by omega)
    simpa only [two, hl1, hl2, not_false_eq_true, and_false, false_and, or_self] using h.2.1.1 t hx
  have hx := h.2.1.2 t ht
  simp [two, x0] at hx
  obtain ⟨x1, x2⟩ := hx
  have d1 : t + 1 ∈ D := by
    have hl := lower (t + 1) 2 (by omega)
    rcases h.2.1.1 _ x1 with ⟨hd, _, _⟩ | ⟨hd, _, _⟩ | ⟨_, _, hd⟩
    · exact hd
    · exact hd
    · exact (hl hd).elim
  have hX : ({t + 1, t + 2} : Finset ℕ) ⊆ X := by simp [Finset.insert_subset_iff, x1, x2]
  have hD : ({t, t + 1} : Finset ℕ) ⊆ D := by simp [Finset.insert_subset_iff, ht, d1]
  obtain ⟨hx', hd'⟩ := h.2.2 _ (Finset.mem_powerset.mpr hX) _ (Finset.mem_powerset.mpr hD)
    (by simp) (square t)
  exact ⟨t, hx'.symm, hd'.symm⟩

/-- A chordless cycle with consecutive parents moves precisely two leaves. -/
theorem size_bound {X D : Finset ℕ} (h : cycle X D) : X.card = 2 ∧ D.card = 2 := by
  obtain ⟨t, rfl, rfl⟩ := classify h
  simp

/-- With core 0–5–1–2, leaves 3 and 4 can exchange differences 2 and 3. -/
theorem four_cycle : cycle {3,4} {2,3} := by
  refine ⟨by decide, by decide, ?_⟩
  decide +kernel

#print axioms classify
#print axioms size_bound
#print axioms four_cycle

end SpanTwo
