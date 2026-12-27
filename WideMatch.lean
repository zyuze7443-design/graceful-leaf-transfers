module

public import WideTriple

/-!
# Two completions of the induced cycle at fixed offsets

Translate the relative coordinates by q+1. Each leaf may use any of the
three parents 0, p, q. Every assignment filling the prescribed differences
must choose one of the two alternating perfect matchings of the cycle.
-/

@[expose] public section

namespace WideTriple

variable {p q n i j : ℕ}

def absLeaf (p q n i : ℕ) := q + 1 + leaf p q n i
def absGap (p q n i : ℕ) := q + 1 + gap p q n i
def absLeafSet (p q n : ℕ) := (Finset.range (size n)).image (absLeaf p q n)
def absGapSet (p q n : ℕ) := (Finset.range (size n)).image (absGap p q n)

theorem absLeaf_injOn (hw : Wide p q) (hn : 2 ≤ n) :
    Set.InjOn (absLeaf p q n) ↑(Finset.range (size n)) :=
  fun _ hi _ hj he => leaf_injOn hw hn hi hj (Nat.add_left_cancel he)

theorem absGap_injOn (hw : Wide p q) (hn : 2 ≤ n) :
    Set.InjOn (absGap p q n) ↑(Finset.range (size n)) :=
  fun _ hi _ hj he => gap_injOn hw hn hi hj (Nat.add_left_cancel he)

theorem absLeaf_bounds (hw : Wide p q) (hn : 2 ≤ n) (hi : i < size n) :
    q + 1 < absLeaf p q n i ∧ absLeaf p q n i ≤ q + 1 + (2*p + n*q) := by
  have h := leaf_bounds hw hn hi
  unfold absLeaf
  unfold top at h
  omega

theorem absTop_mem (hw : Wide p q) (hn : 2 ≤ n) :
    q + 1 + (2*p + n*q) ∈ absLeafSet p q n := by
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (top_mem hw hn)
  exact Finset.mem_image.mpr ⟨i, hi, congrArg (q + 1 + ·) he⟩

theorem absGapSet_eq (hw : Wide p q) (hn : 2 ≤ n) :
    absGapSet p q n = insert (q + 1) ((absLeafSet p q n).erase (q + 1 + (2*p + n*q))) := by
  have hg : absGapSet p q n = (gapSet p q n).image (q + 1 + ·) := by
    rw [gapSet, Finset.image_image]
    rfl
  have hl : absLeafSet p q n = (leafSet p q n).image (q + 1 + ·) := by
    rw [leafSet, Finset.image_image]
    rfl
  rw [hg, hl, gapSet_eq hw hn, Finset.image_insert, Nat.add_zero]
  congr 1
  ext x
  simp only [Finset.mem_erase, Finset.mem_image, top]
  constructor
  · rintro ⟨y, ⟨hy, hym⟩, rfl⟩
    exact ⟨by omega, y, hym, rfl⟩
  · rintro ⟨hx, y, hym, rfl⟩
    exact ⟨y, ⟨by omega, hym⟩, rfl⟩

def Allowed (p q a : ℕ) : Prop := a = 0 ∨ a = p ∨ a = q

/-- The function f assigns a parent to each leaf index. Only indices below size n matter. -/
def Good (p q n : ℕ) (f : ℕ → ℕ) : Prop :=
  (∀ i < size n, Allowed p q (f i)) ∧
  (Finset.range (size n)).image (fun i => absLeaf p q n i - f i) = absGapSet p q n

def first (p q n i : ℕ) := absLeaf p q n i - absGap p q n i
def second (p q n i : ℕ) := absLeaf p q n i - absGap p q n (nextIndex n i)

private lemma next_lt (n i : ℕ) : nextIndex n i < size n := by
  unfold nextIndex size
  split <;> omega

private lemma move (hw : Wide p q) (hn : 2 ≤ n) (hi : i < size n)
    (h : j = i ∨ j = nextIndex n i) :
    Allowed p q (absLeaf p q n i - absGap p q n j) ∧
    absLeaf p q n i - (absLeaf p q n i - absGap p q n j) = absGap p q n j := by
  have hj : j < size n := h.elim (fun e => e.symm ▸ hi) (fun e => e.symm ▸ next_lt n i)
  have := (incidence hw hn hi hj).mpr h
  unfold absLeaf absGap Allowed
  omega

theorem first_ne_second (hw : Wide p q) (hn : 2 ≤ n) (hi : i < size n) :
    first p q n i ≠ second p q n i := by
  intro h
  have e : absGap p q n i = absGap p q n (nextIndex n i) := by
    calc
      _ = absLeaf p q n i - first p q n i := (move hw hn hi (Or.inl rfl)).2.symm
      _ = _ := h ▸ (move hw hn hi (Or.inr rfl)).2
  have eqIdx := absGap_injOn hw hn (Finset.mem_range.mpr hi)
    (Finset.mem_range.mpr (next_lt n i)) e
  unfold nextIndex size at eqIdx
  split at eqIdx <;> omega

private lemma first_case (hw : Wide p q) (hn : 2 ≤ n) {f : ℕ → ℕ}
    (h : ∀ i < size n, f i = first p q n i) : Good p q n f := by
  refine ⟨fun i hi => by rw [h i hi]; exact (move hw hn hi (Or.inl rfl)).1, ?_⟩
  apply Finset.image_congr
  intro i hi
  change absLeaf p q n i - f i = absGap p q n i
  rw [h i (Finset.mem_range.mp hi)]
  exact (move hw hn (Finset.mem_range.mp hi) (Or.inl rfl)).2

private lemma second_case (hw : Wide p q) (hn : 2 ≤ n) {f : ℕ → ℕ}
    (h : ∀ i < size n, f i = second p q n i) : Good p q n f := by
  refine ⟨fun i hi => by rw [h i hi]; exact (move hw hn hi (Or.inr rfl)).1, ?_⟩
  have eqn (i : ℕ) (hi : i < size n) :
      absLeaf p q n i - f i = absGap p q n (nextIndex n i) := by
    rw [h i hi]
    exact (move hw hn hi (Or.inr rfl)).2
  ext d
  constructor
  · intro hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨_, Finset.mem_range.mpr (next_lt n i),
      (eqn i (Finset.mem_range.mp hi)).symm⟩
  · intro hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hj' := Finset.mem_range.mp hj
    obtain ⟨i, hi, e⟩ : ∃ i < size n, nextIndex n i = j := by
      refine ⟨if j = 0 then size n - 1 else j - 1, ?_, ?_⟩
      · unfold size at *
        split <;> omega
      · unfold nextIndex
        unfold size at *
        split_ifs <;> omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, (eqn i hi).trans (congrArg _ e)⟩

theorem first_good (hw : Wide p q) (hn : 2 ≤ n) : Good p q n (first p q n) :=
  first_case hw hn (fun _ _ => rfl)

theorem second_good (hw : Wide p q) (hn : 2 ≤ n) : Good p q n (second p q n) :=
  second_case hw hn (fun _ _ => rfl)

private lemma choice (hw : Wide p q) (hn : 2 ≤ n) {f : ℕ → ℕ}
    (hg : Good p q n f) (hi : i < size n) :
    f i = first p q n i ∨ f i = second p q n i := by
  have hd : absLeaf p q n i - f i ∈ absGapSet p q n := by
    rw [← hg.2]
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hd
  have ha := hg.1 i hi
  have hpq := hw.hpq
  unfold Allowed at ha
  unfold absLeaf absGap at he
  have ht := (incidence hw hn hi (Finset.mem_range.mp hj)).mp (by omega)
  rcases ht with rfl | rfl
  · left
    unfold first absLeaf absGap
    omega
  · right
    unfold second absLeaf absGap
    omega

/-- A choice of the successor at any leaf forces that choice at the next leaf. -/
private lemma forced (hw : Wide p q) (hn : 2 ≤ n) {f : ℕ → ℕ}
    (hg : Good p q n f) (hi : i < size n) (h : f i = second p q n i) :
    f (nextIndex n i) = second p q n (nextIndex n i) := by
  have hinj : Set.InjOn (fun i => absLeaf p q n i - f i) ↑(Finset.range (size n)) := by
    apply Finset.card_image_iff.mp
    rw [hg.2, absGapSet, Finset.card_image_iff.mpr (absGap_injOn hw hn)]
  apply (choice hw hn hg (next_lt n i)).resolve_left
  intro h'
  have he : i = nextIndex n i := by
    apply hinj (Finset.mem_range.mpr hi) (Finset.mem_range.mpr (next_lt n i))
    simp only [h, h']
    exact (move hw hn hi (Or.inr rfl)).2.trans (move hw hn (next_lt n i) (Or.inl rfl)).2.symm
  unfold nextIndex size at he
  split at he <;> omega

/-- The two alternating matchings exhaust the legal assignments on the movable leaves. -/
theorem good_iff (hw : Wide p q) (hn : 2 ≤ n) (f : ℕ → ℕ) :
    Good p q n f ↔ (∀ i < size n, f i = first p q n i) ∨
      (∀ i < size n, f i = second p q n i) := by
  refine ⟨fun hg => ?_, fun h => h.elim (first_case hw hn) (second_case hw hn)⟩
  have run (i : ℕ) (h : f i = second p q n i) :
      ∀ j, i ≤ j → j < size n → f j = second p q n j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact fun _ => h
    | succ j _ ih =>
      intro hj'
      have hnext := forced hw hn hg (by omega : j < size n) (ih (by omega))
      simpa [nextIndex, hj'] using hnext
  by_cases h : f 0 = second p q n 0
  · exact Or.inr (fun j hj => run 0 h j (Nat.zero_le j) hj)
  · left
    intro i hi
    apply (choice hw hn hg hi).resolve_right
    intro hi'
    have hlast := run i hi' (size n - 1) (by omega) (by omega)
    have hzero := forced hw hn hg (by omega : size n - 1 < size n) hlast
    exact h (by simpa [nextIndex, show ¬ (size n - 1 + 1 < size n) by omega] using hzero)

/-- One legal move with a bound on how many designated leaves may change parent. -/
def Step (p q n budget : ℕ) (f g : ℕ → ℕ) : Prop :=
  Good p q n f ∧ Good p q n g ∧
    ((Finset.range (size n)).filter (fun i => f i ≠ g i)).card ≤ budget

/-- Allowing arbitrarily many intermediate configurations does not lower the
number of leaves that must be changed simultaneously. -/
theorem reachable_iff (hw : Wide p q) (hn : 2 ≤ n) (budget : ℕ) :
    Relation.ReflTransGen (Step p q n budget) (first p q n) (second p q n) ↔
      size n ≤ budget := by
  constructor
  · intro path
    by_contra hsmall
    have invariant {g : ℕ → ℕ}
        (walk : Relation.ReflTransGen (Step p q n budget) (first p q n) g) :
        ∀ i < size n, g i = first p q n i := by
      induction walk with
      | refl => exact fun _ _ => rfl
      | @tail f g _ step ih =>
        obtain ⟨_, hg, hcount⟩ := step
        apply ((good_iff hw hn g).mp hg).resolve_right
        intro hsecond
        have hall : ∀ i ∈ Finset.range (size n), f i ≠ g i := by
          intro i hi
          have h := Finset.mem_range.mp hi
          rw [ih i h, hsecond i h]
          exact first_ne_second hw hn h
        rw [Finset.filter_true_of_mem hall, Finset.card_range] at hcount
        exact hsmall hcount
    have hzero : 0 < size n := by unfold size; omega
    exact first_ne_second hw hn hzero (invariant path 0 hzero).symm
  · intro hbig
    refine Relation.ReflTransGen.single ⟨first_good hw hn, second_good hw hn, ?_⟩
    exact (Finset.card_filter_le _ _).trans (by simpa using hbig)

#print axioms good_iff
#print axioms first_good
#print axioms second_good
#print axioms first_ne_second
#print axioms absGapSet_eq
#print axioms reachable_iff

end WideTriple
