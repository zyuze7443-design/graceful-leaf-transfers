module

public import SpanThree
public import MatchingBound

/-!
# Reconfiguring leaf assignments for offsets {0, 1, 2} and {0, 1, 3}

Here a matching assigns each leaf its edge difference. If all leaf labels
exceed the three possible parent labels, the parent is recovered uniquely
by subtraction. Thus changing at most B matched differences changes at most
B parent choices. The budget B is per step, not a bound on the path length.
-/

@[expose] public section

namespace SmallMoves

open MatchingBound SpanThree

/-- Incidence between a leaf x and an available difference d, with offsets 0, 1, t. -/
def edge (t x d : ℕ) : Prop := x = d ∨ x = d + 1 ∨ x = d + t

/-- Translate an explicit three-slot degree test to the predicate used
for abstract bipartite matching reconfiguration. Disabled slots may coincide. -/
private lemma slots {H : ℕ → Prop} {P Q R : Prop} {a b c : ℕ}
    (hw : ∀ z, H z ↔ (P ∧ z = a) ∨ (Q ∧ z = b) ∨ (R ∧ z = c))
    (hab : P → Q → a ≠ b) (hac : P → R → a ≠ c) (hbc : Q → R → b ≠ c) :
    ExactlyTwo H ↔ two P Q R := by
  constructor
  · rintro ⟨u, v, huv, h⟩
    have hu := (hw u).mp ((h u).mpr (Or.inl rfl))
    have hv := (hw v).mp ((h v).mpr (Or.inr rfl))
    have ha : P → a = u ∨ a = v := fun hp => (h a).mp ((hw a).mpr (Or.inl ⟨hp, rfl⟩))
    have hb : Q → b = u ∨ b = v := fun hq => (h b).mp ((hw b).mpr (Or.inr (Or.inl ⟨hq, rfl⟩)))
    have hc : R → c = u ∨ c = v := fun hr => (h c).mp ((hw c).mpr (Or.inr (Or.inr ⟨hr, rfl⟩)))
    unfold two
    grind
  · rintro (⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩)
    · exact ⟨a, b, hab hp hq, fun z => by simp [hw, hp, hq, hr]⟩
    · exact ⟨a, c, hac hp hr, fun z => by simp [hw, hp, hq, hr]⟩
    · exact ⟨b, c, hbc hq hr, fun z => by simp [hw, hp, hq, hr]⟩

private lemma left_degree {t : ℕ} (ht : 1 < t) (x : ℕ) (D : Finset ℕ) :
    ExactlyTwo (fun d => d ∈ D ∧ edge t x d) ↔
      two (x ∈ D) (1 ≤ x ∧ x - 1 ∈ D) (t ≤ x ∧ x - t ∈ D) := by
  refine slots (a := x) (b := x - 1) (c := x - t) ?_ ?_ ?_ ?_
  · intro z
    unfold edge
    grind
  · rintro _ ⟨_, _⟩
    omega
  · rintro _ ⟨_, _⟩
    omega
  · rintro _ ⟨_, _⟩
    omega

private lemma right_degree {t : ℕ} (ht : 1 < t) (d : ℕ) (X : Finset ℕ) :
    ExactlyTwo (fun x => x ∈ X ∧ edge t x d) ↔ two (d ∈ X) (d + 1 ∈ X) (d + t ∈ X) := by
  refine slots (a := d) (b := d + 1) (c := d + t) ?_ ?_ ?_ ?_
  · intro z
    unfold edge
    grind
  all_goals intros; omega

private lemma cycle_iff {t : ℕ} (X D : Finset ℕ)
    (deg : Finset ℕ → Finset ℕ → Prop)
    (hr : ∀ Y E, Regular (edge t) Y E ↔ deg Y E) :
    Cycle (edge t) X D ↔ (D.Nonempty ∧ deg X D ∧
      ∀ Y ∈ X.powerset, ∀ E ∈ D.powerset, E.Nonempty → deg Y E → Y = X ∧ E = D) := by
  simp only [Cycle, hr, Finset.mem_powerset]

/-- For an offset of three, induced cycles use at most four rows. -/
theorem bound_three {X D : Finset ℕ} (h : Cycle (edge 3) X D) : X.card ≤ 4 := by
  have hreg (Y E : Finset ℕ) : Regular (edge 3) Y E ↔ SpanThree.regular Y E := by
    simp only [Regular, left_degree (by decide : 1 < 3), right_degree (by decide : 1 < 3),
      SpanThree.regular]
  have hc : SpanThree.cycle X D := (cycle_iff X D _ hreg).mp h
  rcases SpanThree.size_bound hc with h3 | h4 <;> omega

/-- For consecutive offsets, every induced cycle uses just two rows. -/
theorem bound_two {X D : Finset ℕ} (h : Cycle (edge 2) X D) : X.card ≤ 2 := by
  have hreg (Y E : Finset ℕ) : Regular (edge 2) Y E ↔ SpanTwo.regular Y E := by
    simp only [Regular, left_degree (by decide : 1 < 2), right_degree (by decide : 1 < 2),
      SpanTwo.regular]
  have hc : SpanTwo.cycle X D := (cycle_iff X D _ hreg).mp h
  exact (SpanTwo.size_bound hc).1.le

/-- For three consecutive offsets, each step needs at most two changed rows. -/
theorem reachable_two {X D : Finset ℕ} {f g : ℕ → ℕ}
    (hf : Legal (edge 2) X D f) (hg : Legal (edge 2) X D g) :
    Relation.ReflTransGen (Step (edge 2) X D 2) f g :=
  MatchingBound.reachable (fun _ _ _ _ hc => bound_two hc) hf hg

/-- For offsets 0, 1, 3, each step needs at most four changed rows. -/
theorem reachable_three {X D : Finset ℕ} {f g : ℕ → ℕ}
    (hf : Legal (edge 3) X D f) (hg : Legal (edge 3) X D g) :
    Relation.ReflTransGen (Step (edge 3) X D 4) f g :=
  MatchingBound.reachable (fun _ _ _ _ hc => bound_three hc) hf hg

/-- If there are only two assignments on the chosen rows, and they disagree
on all of them, a smaller flip budget cannot connect the pair. -/
private theorem stuck {X D : Finset ℕ} {R : ℕ → ℕ → Prop} {f g : ℕ → ℕ} {B : ℕ}
    (hs : B < X.card) (hd : ∀ x ∈ X, f x ≠ g x)
    (hc : ∀ k, Legal R X D k → Set.EqOn k f ↑X ∨ Set.EqOn k g ↑X) :
    ¬Relation.ReflTransGen (Step R X D B) f g := by
  have stay : ∀ k, Relation.ReflTransGen (Step R X D B) f k → Set.EqOn k f ↑X := by
    intro k hk
    induction hk with
    | refl => exact fun _ _ => rfl
    | @tail i j _ h ih =>
      rcases hc j h.2.1 with hf | hg
      · exact hf
      have hsub : X ⊆ diff X i j := by
        intro x hx
        exact Finset.mem_filter.mpr ⟨hx, by rw [ih hx, hg hx]; exact hd x hx⟩
      exact (hs.not_ge ((Finset.card_le_card hsub).trans h.2.2)).elim
  intro h
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
  exact hd x hx (stay _ h hx).symm

private lemma legal_of_image {X D : Finset ℕ} {t : ℕ} {f : ℕ → ℕ}
    (hc : X.card = D.card) (ha : ∀ x ∈ X, edge t x (f x)) (hi : X.image f = D) :
    Legal (edge t) X D f :=
  ⟨ha, Finset.card_image_iff.mp (by rw [hi, hc]), hi⟩

private lemma available {X D : Finset ℕ} {t : ℕ} {f : ℕ → ℕ}
    (hf : Legal (edge t) X D f) (x : ℕ) (hx : x ∈ X) : edge t x (f x) ∧ f x ∈ D :=
  ⟨hf.adj x hx, by rw [← hf.onto]; exact Finset.mem_image_of_mem _ hx⟩

private lemma unique_differences {X D : Finset ℕ} {t : ℕ} {f : ℕ → ℕ}
    (hf : Legal (edge t) X D f) (a b : ℕ) (ha : a ∈ X) (hb : b ∈ X) (hne : a ≠ b) :
    f a ≠ f b := fun he => hne (hf.inj ha hb he)

/-- The two assignments around the square are distinct and cannot be
joined if each move changes at most one row. -/
theorem sharp_two :
    ∃ f g, Legal (edge 2) {3,4} {2,3} f ∧ Legal (edge 2) {3,4} {2,3} g ∧
      ¬Relation.ReflTransGen (Step (edge 2) {3,4} {2,3} 1) f g := by
  let f : ℕ → ℕ := fun x => x - 1
  let g : ℕ → ℕ := fun x => if x = 3 then 3 else 2
  refine ⟨f, g, legal_of_image (by decide) (by unfold edge; decide) (by decide),
    legal_of_image (by decide) (by unfold edge; decide) (by decide), ?_⟩
  apply stuck (by decide) (by decide)
  intro k hk
  have h3 := available hk 3 (by decide)
  have h4 := available hk 4 (by decide)
  have h34 := unique_differences hk 3 4 (by decide) (by decide) (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at h3 h4
  have h : (k 3 = 2 ∧ k 4 = 3) ∨ (k 3 = 3 ∧ k 4 = 2) := by grind
  rcases h with h | h
  · left
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h, f]
  · right
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [h, g]

/-- The two assignments around the eight-cycle disagree on every leaf and
cannot be joined if each move changes at most three rows. -/
theorem sharp_three :
    ∃ f g, Legal (edge 3) {5,7,8,9} {4,5,6,8} f ∧ Legal (edge 3) {5,7,8,9} {4,5,6,8} g ∧
      ¬Relation.ReflTransGen (Step (edge 3) {5,7,8,9} {4,5,6,8} 3) f g := by
  let f : ℕ → ℕ := fun x => if x = 8 then 5 else x - 1
  let g : ℕ → ℕ := fun x => if x = 7 ∨ x = 9 then x - 3 else x
  refine ⟨f, g, legal_of_image (by decide) (by unfold edge; decide) (by decide),
    legal_of_image (by decide) (by unfold edge; decide) (by decide), ?_⟩
  apply stuck (by decide) (by decide)
  intro k hk
  have h5 := available hk 5 (by decide)
  have h7 := available hk 7 (by decide)
  have h8 := available hk 8 (by decide)
  have h9 := available hk 9 (by decide)
  have h57 := unique_differences hk 5 7 (by decide) (by decide) (by decide)
  have h58 := unique_differences hk 5 8 (by decide) (by decide) (by decide)
  have h79 := unique_differences hk 7 9 (by decide) (by decide) (by decide)
  have h89 := unique_differences hk 8 9 (by decide) (by decide) (by decide)
  simp only [edge, Finset.mem_insert, Finset.mem_singleton] at h5 h7 h8 h9
  have h : (k 5 = 4 ∧ k 7 = 6 ∧ k 8 = 5 ∧ k 9 = 8) ∨
      (k 5 = 5 ∧ k 7 = 4 ∧ k 8 = 8 ∧ k 9 = 6) := by omega
  rcases h with h | h
  · left
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h, f]
  · right
    intro x hx
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [h, g]

#print axioms bound_two
#print axioms bound_three
#print axioms reachable_two
#print axioms reachable_three
#print axioms sharp_two
#print axioms sharp_three

end SmallMoves
