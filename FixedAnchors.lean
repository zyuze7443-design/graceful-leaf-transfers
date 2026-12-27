module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Range

/-!
# A family of leaf transfers with fixed parent labels 0, 1 and 4

Let t ≥ 2. The movable leaves have labels 6, 7, 9, ..., 4t+5 and 4t+4.
The missing lengths are obtained by replacing 4t+5 with 5. These sets
occur in an actual tree on 0,...,4t+10. On the remaining vertices take
the star centered at 0, replacing the edge (0,5) by (5,4t+10).

In the cyclic order below, leaf i can supply precisely gap i or its
successor. The two resulting assignments differ at all 2t+2 leaves.
This file proves the arithmetic classification, including the exact
difference set, independently of the tree representation.
-/

@[expose] public section

namespace FixedAnchors

def size (t : ℕ) := 2 * t + 2

/-- The movable labels in cyclic order. -/
def leaf (t i : ℕ) : ℕ :=
  if i = 0 then 6
  else if i ≤ t then 4 * i + 3
  else if i = t + 1 then 4 * t + 4
  else 4 * (size t - i) + 5

/-- The missing lengths in cyclic order. -/
def gap (t j : ℕ) : ℕ :=
  if j = 0 then 5
  else if j = 1 then 6
  else if j ≤ t + 1 then 4 * j - 1
  else if j = t + 2 then 4 * t + 4
  else 4 * (size t - j) + 5

def leafSet (t : ℕ) := (Finset.range (size t)).image (leaf t)
def gapSet (t : ℕ) := (Finset.range (size t)).image (gap t)

def Allowed (a : ℕ) : Prop := a = 0 ∨ a = 1 ∨ a = 4

/-- p i is the parent label of leaf i. Values outside the range are ignored. -/
def Good (t : ℕ) (p : ℕ → ℕ) : Prop :=
  (∀ i < size t, Allowed (p i)) ∧
  (Finset.range (size t)).image (fun i => leaf t i - p i) = gapSet t

def nextIndex (t i : ℕ) := if i + 1 < size t then i + 1 else 0

def first (t i : ℕ) := leaf t i - gap t i
def second (t i : ℕ) := leaf t i - gap t (nextIndex t i)

theorem leaf_bounds {t i : ℕ} (ht : 2 ≤ t) (hi : i < size t) :
    6 ≤ leaf t i ∧ leaf t i ≤ 5 + 4 * t := by
  unfold leaf
  unfold size at *
  split_ifs <;> omega

theorem gap_bounds {t i : ℕ} (ht : 2 ≤ t) (hi : i < size t) :
    5 ≤ gap t i ∧ gap t i < 5 + 4 * t := by
  unfold gap
  unfold size at *
  split_ifs <;> omega

theorem leaf_injOn {t : ℕ} (ht : 2 ≤ t) :
    Set.InjOn (leaf t) ↑(Finset.range (size t)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, size] at hi hj
  unfold leaf size at he
  split_ifs at he <;> omega

theorem gap_injOn {t : ℕ} (ht : 2 ≤ t) :
    Set.InjOn (gap t) ↑(Finset.range (size t)) := by
  intro i hi j hj he
  simp only [Finset.mem_coe, Finset.mem_range, size] at hi hj
  unfold gap size at he
  split_ifs at he <;> omega

theorem leafSet_card {t : ℕ} (ht : 2 ≤ t) : (leafSet t).card = size t := by
  rw [leafSet, Finset.card_image_iff.mpr (leaf_injOn ht), Finset.card_range]

theorem gapSet_card {t : ℕ} (ht : 2 ≤ t) : (gapSet t).card = size t := by
  rw [gapSet, Finset.card_image_iff.mpr (gap_injOn ht), Finset.card_range]

theorem top_mem {t : ℕ} (ht : 2 ≤ t) : 5 + 4 * t ∈ leafSet t := by
  have top_value (i : ℕ) (hi : i = t + 2) : leaf t i = 5 + 4 * t := by
    unfold leaf size
    split_ifs <;> omega
  exact Finset.mem_image.mpr ⟨t + 2, Finset.mem_range.mpr (by unfold size; omega), top_value _ rfl⟩

theorem gapSet_eq {t : ℕ} (ht : 2 ≤ t) :
    gapSet t = insert 5 ((leafSet t).erase (5 + 4 * t)) := by
  have hsub : gapSet t ⊆ insert 5 ((leafSet t).erase (5 + 4 * t)) := by
    intro d hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    have hi' := Finset.mem_range.mp hi
    rw [Finset.mem_insert]
    by_cases h0 : i = 0
    · left
      subst i
      rfl
    right
    refine Finset.mem_erase.mpr ⟨(gap_bounds ht hi').2.ne, ?_⟩
    by_cases h : i ≤ t + 2
    · refine Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), ?_⟩
      unfold gap leaf size
      split_ifs <;> omega
    · refine Finset.mem_image.mpr ⟨i, hi, ?_⟩
      unfold gap leaf size
      split_ifs <;> omega
  apply Finset.eq_of_subset_of_card_le hsub
  have h := Finset.card_insert_le 5 ((leafSet t).erase (5 + 4 * t))
  rw [Finset.card_erase_of_mem (top_mem ht), leafSet_card ht] at h
  rw [gapSet_card ht]
  unfold size at *
  omega

set_option maxHeartbeats 1500000 in
/-- Exact incidence between leaf labels and missing lengths. -/
theorem incidence {t i j : ℕ} (ht : 2 ≤ t) (hi : i < size t) (hj : j < size t) :
    (leaf t i = gap t j ∨ leaf t i = gap t j + 1 ∨ leaf t i = gap t j + 4) ↔
      j = i ∨ j = nextIndex t i := by
  unfold leaf gap nextIndex
  unfold size at *
  split_ifs <;> omega

private lemma next_lt (t i : ℕ) : nextIndex t i < size t := by
  unfold nextIndex size
  split <;> omega

private lemma next_ne (t i : ℕ) : nextIndex t i ≠ i := by
  unfold nextIndex size
  split <;> omega

private lemma supplies {t i j : ℕ} (ht : 2 ≤ t) (hi : i < size t) (hj : j < size t)
    (h : j = i ∨ j = nextIndex t i) :
    Allowed (leaf t i - gap t j) ∧ leaf t i - (leaf t i - gap t j) = gap t j := by
  have := (incidence ht hi hj).mpr h
  unfold Allowed
  omega

private lemma supplies_first {t i : ℕ} (ht : 2 ≤ t) (hi : i < size t) :
    Allowed (first t i) ∧ leaf t i - first t i = gap t i :=
  supplies ht hi hi (.inl rfl)

private lemma supplies_second {t i : ℕ} (ht : 2 ≤ t) (hi : i < size t) :
    Allowed (second t i) ∧ leaf t i - second t i = gap t (nextIndex t i) :=
  supplies ht hi (next_lt t i) (.inr rfl)

theorem first_ne_second {t i : ℕ} (ht : 2 ≤ t) (hi : i < size t) :
    first t i ≠ second t i := by
  intro he
  apply next_ne t i
  apply gap_injOn ht (Finset.mem_range.mpr (next_lt t i)) (Finset.mem_range.mpr hi)
  rw [← (supplies_second ht hi).2, ← (supplies_first ht hi).2, he]

theorem first_good {t : ℕ} (ht : 2 ≤ t) : Good t (first t) := by
  refine ⟨fun _ hi => (supplies_first ht hi).1, ?_⟩
  exact Finset.image_congr fun i hi => (supplies_first ht (Finset.mem_range.mp hi)).2

theorem second_good {t : ℕ} (ht : 2 ≤ t) : Good t (second t) := by
  refine ⟨fun _ hi => (supplies_second ht hi).1, ?_⟩
  ext d
  constructor
  · intro hd
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_image.mpr ⟨nextIndex t i, Finset.mem_range.mpr (next_lt t i),
      (supplies_second ht (Finset.mem_range.mp hi)).2.symm⟩
  · intro hd
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hd
    have hj' := Finset.mem_range.mp hj
    let i := if j = 0 then size t - 1 else j - 1
    have hi : i < size t := by unfold i size; split <;> unfold size at hj' <;> omega
    have hs : nextIndex t i = j := by
      unfold nextIndex i size
      unfold size at hj'
      split_ifs <;> omega
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, by rw [(supplies_second ht hi).2, hs]⟩

private lemma options {t i : ℕ} (ht : 2 ≤ t) {p : ℕ → ℕ} (hp : Good t p)
    (hi : i < size t) : p i = first t i ∨ p i = second t i := by
  have hd : leaf t i - p i ∈ gapSet t := by
    rw [← hp.2]
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hi)
  obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hd
  have ha := hp.1 i hi
  have hb := (leaf_bounds ht hi).1
  unfold Allowed at ha
  have hm := (incidence ht hi (Finset.mem_range.mp hj)).mp (by omega)
  rcases hm with rfl | rfl
  · left
    unfold first
    omega
  · right
    unfold second
    omega

/-- Supplying the next gap forces the next leaf to do the same. -/
private lemma force_next {t i : ℕ} (ht : 2 ≤ t) {p : ℕ → ℕ} (hp : Good t p)
    (hi : i < size t) (he : p i = second t i) :
    p (nextIndex t i) = second t (nextIndex t i) := by
  have hinj : Set.InjOn (fun j => leaf t j - p j) ↑(Finset.range (size t)) := by
    apply Finset.card_image_iff.mp
    rw [hp.2, gapSet_card ht, Finset.card_range]
  apply (options ht hp (next_lt t i)).resolve_left
  intro h
  apply next_ne t i
  apply hinj (Finset.mem_range.mpr (next_lt t i)) (Finset.mem_range.mpr hi)
  dsimp only
  rw [he, h, (supplies_second ht hi).2, (supplies_first ht (next_lt t i)).2]

private lemma propagate {t i : ℕ} (ht : 2 ≤ t) {p : ℕ → ℕ} (hp : Good t p)
    (he : p i = second t i) :
    ∀ j, i ≤ j → j < size t → p j = second t j := by
  intro j h
  induction j, h using Nat.le_induction with
  | base => exact fun _ => he
  | succ j hj ih =>
    intro hu
    have hs : nextIndex t j = j + 1 := by simp [nextIndex, hu]
    have := force_next ht hp (by omega : j < size t) (ih (by omega))
    rwa [hs] at this

private lemma agree {t : ℕ} {p q : ℕ → ℕ} (hq : Good t q)
    (he : ∀ i < size t, p i = q i) : Good t p := by
  refine ⟨fun i hi => by rw [he i hi]; exact hq.1 i hi, ?_⟩
  rw [← hq.2]
  exact Finset.image_congr fun i hi => by rw [he i (Finset.mem_range.mp hi)]

/-- On the movable leaves, exactly two parent assignments cover all the gaps. -/
theorem good_iff {t : ℕ} (ht : 2 ≤ t) (p : ℕ → ℕ) :
    Good t p ↔ (∀ i < size t, p i = first t i) ∨ (∀ i < size t, p i = second t i) := by
  constructor
  · intro hp
    by_cases h : p 0 = second t 0
    · exact Or.inr fun i hi => propagate ht hp h i (Nat.zero_le _) hi
    left
    intro i hi
    apply (options ht hp hi).resolve_right
    intro he
    have hl : size t - 1 < size t := by unfold size; omega
    have last := propagate ht hp he (size t - 1) (by omega) hl
    have hz := force_next ht hp hl last
    have hend : nextIndex t (size t - 1) = 0 := by unfold nextIndex size; split <;> omega
    rw [hend] at hz
    exact h hz
  · exact fun h => h.elim (agree (first_good ht)) (agree (second_good ht))

/-- Keeping even one leaf fixed forces all leaves to stay fixed. -/
theorem rigid {t : ℕ} (ht : 2 ≤ t) {p q : ℕ → ℕ} (hp : Good t p) (hq : Good t q)
    {i : ℕ} (hi : i < size t) (he : p i = q i) :
    ∀ j < size t, p j = q j := by
  rcases (good_iff ht p).mp hp with h | h <;> rcases (good_iff ht q).mp hq with g | g
  · exact fun j hj => (h j hj).trans (g j hj).symm
  · rw [h i hi, g i hi] at he
    exact (first_ne_second ht hi he).elim
  · rw [h i hi, g i hi] at he
    exact (first_ne_second ht hi he.symm).elim
  · exact fun j hj => (h j hj).trans (g j hj).symm

#print axioms gapSet_eq
#print axioms incidence
#print axioms first_ne_second
#print axioms good_iff
#print axioms rigid

end FixedAnchors
