module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# From leaf assignments to actual trees

Number the vertices from 0 to m. Each nonzero vertex chooses a parent, and
the second iterate of the parent function is zero. The graph is a tree.
For the particular core used here, a star with one edge rerouted, the
identity labeling is graceful exactly when the movable leaves fill the gaps.
-/

@[expose] public section

namespace StarCore

open SimpleGraph Finset

abbrev V (m : ℕ) := Fin (m + 1)

def parent (m : ℕ) (f : ℕ → ℕ) (v : V m) : V m := Fin.ofNat (m+1) (f v.val)

def edges (m : ℕ) (f : ℕ → ℕ) : Finset (Sym2 (V m)) :=
  (univ.erase (0 : V m)).image fun v => s(v, parent m f v)

abbrev graph (m : ℕ) (f : ℕ → ℕ) :=
  fromEdgeSet (↑(edges m f) : Set (Sym2 (V m)))

def weight {m : ℕ} (e : Sym2 (V m)) : ℕ :=
  e.lift ⟨fun u v => ((u.val : ℤ) - v.val).natAbs,
    fun u v => by
      show ((u.val : ℤ) - v.val).natAbs = ((v.val : ℤ) - u.val).natAbs
      rw [← Int.natAbs_neg, neg_sub]⟩

/-- This is the graceful labeling predicate with the witness fixed to Fin.val. -/
def Graceful {m : ℕ} (G : SimpleGraph (V m)) [Fintype G.edgeSet] : Prop :=
  G.IsTree ∧ Function.Injective (Fin.val : V m → ℕ) ∧
  (∀ v : V m, v.val ≤ G.edgeFinset.card) ∧
  G.edgeFinset.image weight = Icc 1 G.edgeFinset.card

structure Shallow (m : ℕ) (f : ℕ → ℕ) : Prop where
  bound : ∀ x ≤ m, f x ≤ m
  twice : ∀ x ≤ m, f (f x) = 0

namespace Shallow

variable {m : ℕ} {f : ℕ → ℕ} (h : Shallow m f)
include h

lemma value (v : V m) : (parent m f v).val = f v.val :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le (h.bound _ (Nat.le_of_lt_succ v.isLt)))

lemma up (v : V m) : parent m f (parent m f v) = 0 := by
  apply Fin.ext
  rw [h.value, h.value, h.twice _ (Nat.le_of_lt_succ v.isLt)]
  rfl

lemma edge_eq : (graph m f).edgeFinset = edges m f := by
  ext e
  rw [mem_edgeFinset, edgeSet_fromEdgeSet]
  refine ⟨fun he => he.1, fun he => ⟨he, ?_⟩⟩
  obtain ⟨v, hv, rfl⟩ := mem_image.mp he
  intro hd
  have heq : v = parent m f v := hd
  exact (mem_erase.mp hv).1 (heq.trans ((congrArg (parent m f) heq).trans (h.up v)))

theorem isTree : (graph m f).IsTree := by
  have adj (v : V m) (hv : v ≠ 0) : (graph m f).Adj v (parent m f v) := by
    rw [← mem_edgeSet, ← mem_edgeFinset, h.edge_eq]
    exact mem_image.mpr ⟨v, mem_erase.mpr ⟨hv, mem_univ _⟩, rfl⟩
  have conn : (graph m f).Connected := by
    rw [connected_iff_exists_forall_reachable]
    refine ⟨0, fun v => ?_⟩
    by_cases hv : v = 0
    · subst v
      exact Reachable.refl _
    apply Reachable.symm
    have step := (adj v hv).reachable
    by_cases hp : parent m f v = 0
    · rwa [hp] at step
    · have next := (adj _ hp).reachable
      rw [h.up] at next
      exact step.trans next
  apply isTree_iff_connected_and_card.mpr
  refine ⟨conn, le_antisymm ?_ conn.card_vert_le_card_edgeSet_add_one⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, h.edge_eq, Nat.card_eq_fintype_card]
  have hl : (edges m f).card ≤ (univ.erase (0 : V m)).card := card_image_le
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hl
  rw [Fintype.card_fin]
  omega

/-- An exact criterion in terms of the differences on the child-parent edges. -/
theorem graceful_iff :
    Graceful (graph m f) ↔
      ∀ d, 1 ≤ d → d ≤ m → ∃ x, 1 ≤ x ∧ x ≤ m ∧ ((x : ℤ) - f x).natAbs = d := by
  have hc := h.isTree.card_edgeFinset
  rw [Fintype.card_fin] at hc
  have he : (graph m f).edgeFinset.card = m := Nat.succ.inj hc
  have mem (d : ℕ) : d ∈ (graph m f).edgeFinset.image weight ↔
      ∃ x, 1 ≤ x ∧ x ≤ m ∧ ((x : ℤ) - f x).natAbs = d := by
    rw [h.edge_eq, edges, image_image]
    constructor
    · intro hd
      obtain ⟨v, hv, heq⟩ := mem_image.mp hd
      have hn : v.val ≠ 0 := fun e => (mem_erase.mp hv).1 (Fin.ext e)
      change ((v.val : ℤ) - (parent m f v).val).natAbs = d at heq
      rw [h.value] at heq
      exact ⟨v.val, by omega, Nat.le_of_lt_succ v.isLt, heq⟩
    · rintro ⟨x, hp, hx, hd⟩
      let v : V m := ⟨x, Nat.lt_succ_of_le hx⟩
      have hn : v ≠ 0 := fun e => (show x ≠ 0 by omega) (congrArg Fin.val e)
      refine mem_image.mpr ⟨v, mem_erase.mpr ⟨hn, mem_univ _⟩, ?_⟩
      change ((v.val : ℤ) - (parent m f v).val).natAbs = d
      rw [h.value]
      exact hd
  constructor
  · intro hg d hd hu
    apply (mem d).mp
    rw [hg.2.2.2, he]
    exact mem_Icc.mpr ⟨hd, hu⟩
  · intro cover
    refine ⟨h.isTree, Fin.val_injective, fun v => he.symm ▸ Nat.le_of_lt_succ v.isLt, ?_⟩
    rw [he]
    symm
    refine eq_of_subset_of_card_le ?_ ?_
    · intro d hd
      exact (mem d).mpr (cover d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
    · rw [Nat.card_Icc]
      exact card_image_le.trans (by omega)

end Shallow

/-- There are n different movable labels in (r,b], including b. The
largest vertex of the tree will be r + b. -/
structure Layout (r b n : ℕ) (x : ℕ → ℕ) : Prop where
  pos : 0 < r
  bounds : ∀ i < n, r < x i ∧ x i ≤ b
  inj : Set.InjOn x ↑(range n)
  top : b ∈ (range n).image x

def gaps (r b n : ℕ) (x : ℕ → ℕ) : Finset ℕ :=
  insert r (((range n).image x).erase b)

/-- Move the original star edge at r to r+b. Each marked label x i has
parent p i. On all other labels the parent is zero. -/
noncomputable def attach (r b n : ℕ) (x p : ℕ → ℕ) (v : ℕ) : ℕ := by
  classical
  exact if v = r then r + b else
    if h : ∃ i < n, x i = v then p h.choose else 0

noncomputable abbrev tree (r b n : ℕ) (x p : ℕ → ℕ) :=
  graph (r+b) (attach r b n x p)

namespace Layout

variable {r b n : ℕ} {x p : ℕ → ℕ} (L : Layout r b n x)
include L

lemma lt : r < b := by
  obtain ⟨i, hi, he⟩ := mem_image.mp L.top
  exact he ▸ (L.bounds i (mem_range.mp hi)).1

omit L in
lemma outside (p : ℕ → ℕ) {v : ℕ} (hv : v ≠ r) (hx : v ∉ (range n).image x) :
    attach r b n x p v = 0 := by
  have h : ¬ ∃ i < n, x i = v := by simpa using hx
  simp [attach, hv, h]

lemma marked (p : ℕ → ℕ) {i : ℕ} (hi : i < n) : attach r b n x p (x i) = p i := by
  have he : ∃ j < n, x j = x i := ⟨i, hi, rfl⟩
  have hc := L.inj (mem_range.mpr he.choose_spec.1) (mem_range.mpr hi) he.choose_spec.2
  simp [attach, (L.bounds _ hi).1.ne', he, hc]

lemma small (p : ℕ → ℕ) {v : ℕ} (hv : v < r) : attach r b n x p v = 0 := by
  apply outside p hv.ne
  intro hm
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  exact (L.bounds _ (mem_range.mp hi)).1.not_ge hv.le

lemma shallow (hp : ∀ i < n, p i < r) : Shallow (r+b) (attach r b n x p) := by
  have atR : attach r b n x p r = r+b := by simp [attach]
  have low {v : ℕ} (hv : v ≠ r) : attach r b n x p v < r := by
    by_cases hm : v ∈ (range n).image x
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
      rw [L.marked p (mem_range.mp hi)]
      exact hp _ (mem_range.mp hi)
    · rw [outside p hv hm]
      exact L.pos
  constructor
  · intro v _
    by_cases hv : v = r
    · rw [hv, atR]
    · exact (low hv).le.trans (Nat.le_add_right _ _)
  · intro v _
    by_cases hv : v = r
    · rw [hv, atR]
      have := L.lt
      have := L.pos
      apply outside p (by omega)
      intro hm
      obtain ⟨i, hi, he⟩ := mem_image.mp hm
      have := (L.bounds _ (mem_range.mp hi)).2
      omega
    · exact L.small p (low hv)

theorem isTree (hp : ∀ i < n, p i < r) : (tree r b n x p).IsTree :=
  (L.shallow hp).isTree

lemma gap_card : (gaps r b n x).card = n := by
  have hr : r ∉ (range n).image x := by
    intro hr
    obtain ⟨i, hi, he⟩ := mem_image.mp hr
    exact (L.bounds _ (mem_range.mp hi)).1.ne' he
  have hpos : 0 < n := by
    obtain ⟨i, hi, _⟩ := mem_image.mp L.top
    exact Nat.zero_lt_of_lt (mem_range.mp hi)
  rw [gaps, card_insert_of_notMem (by simp [hr]), card_erase_of_mem L.top,
    card_image_iff.mpr L.inj, card_range, Nat.sub_add_cancel hpos]

lemma gap_bounds {d : ℕ} (hd : d ∈ gaps r b n x) : r ≤ d ∧ d < b := by
  rcases mem_insert.mp hd with he | hm
  · exact he.symm ▸ ⟨le_rfl, L.lt⟩
  obtain ⟨hne, hm⟩ := mem_erase.mp hm
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  have := L.bounds _ (mem_range.mp hi)
  omega

/-- The exact equivalence, including connectedness and the graph edge set.
The only restriction on choices of parents is that they lie below r. -/
theorem graceful_iff (hp : ∀ i < n, p i < r) :
    Graceful (tree r b n x p) ↔ (range n).image (fun i => x i - p i) = gaps r b n x := by
  rw [(L.shallow hp).graceful_iff]
  have hr := L.pos
  have hb := L.lt
  have atR : attach r b n x p r = r+b := by simp [attach]
  constructor
  · intro cov
    symm
    apply eq_of_subset_of_card_le
    · intro d hd
      have hd' := L.gap_bounds hd
      obtain ⟨v, hv, hv', he⟩ := cov d (by omega) (by omega)
      by_cases hvR : v = r
      · rw [hvR, atR] at he
        omega
      by_cases hm : v ∈ (range n).image x
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
        rw [L.marked p (mem_range.mp hi)] at he
        refine mem_image.mpr ⟨i, hi, ?_⟩
        have := hp i (mem_range.mp hi)
        have := L.bounds i (mem_range.mp hi)
        omega
      · rw [outside p hvR hm] at he
        have hvd : v = d := by omega
        subst v
        rcases mem_insert.mp hd with hd | hd
        · exact (hvR hd).elim
        · exact (hm (mem_erase.mp hd).2).elim
    · rw [L.gap_card]
      exact card_image_le.trans (card_range n).le
  · intro h d hd hu
    by_cases hmem : d ∈ gaps r b n x
    · rw [← h] at hmem
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hmem
      have := L.bounds i (mem_range.mp hi)
      have := hp i (mem_range.mp hi)
      refine ⟨x i, by omega, by omega, ?_⟩
      rw [L.marked p (mem_range.mp hi)]
      omega
    · by_cases hdb : d = b
      · refine ⟨r, hr, by omega, ?_⟩
        rw [atR]
        omega
      simp only [gaps, mem_insert, mem_erase] at hmem
      refine ⟨d, hd, hu, ?_⟩
      rw [outside p (by tauto) (by tauto)]
      omega

/-- The marked vertex really is a leaf with the specified parent. -/
theorem leaf_adj_iff (hp : ∀ i < n, p i < r) {i : ℕ} (hi : i < n)
    (v w : V (r+b)) (hv : v.val = x i) :
    (tree r b n x p).Adj v w ↔ w.val = p i := by
  have h := L.shallow hp
  have hv0 : v ≠ 0 := by
    have := L.bounds _ hi
    intro he
    rw [he] at hv
    simp only [Fin.val_zero] at hv
    omega
  have hval : (parent (r+b) (attach r b n x p) v).val = p i := by
    rw [h.value, hv, L.marked p hi]
  rw [← mem_edgeSet, ← mem_edgeFinset, h.edge_eq, edges, mem_image]
  constructor
  · rintro ⟨u, _, he⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, h1⟩ | ⟨_, h1⟩
    · exact (congrArg Fin.val h1.symm).trans hval
    · have hu := h.up u
      rw [h1] at hu
      rw [hu, Fin.val_zero] at hval
      have hu' := h.value u
      rw [h1, hv] at hu'
      by_cases he : u.val = r
      · have := L.pos
        have := L.bounds _ hi
        simp [he, attach] at hu'
        omega
      · by_cases hm : u.val ∈ (range n).image x
        · obtain ⟨j, hj, hj'⟩ := mem_image.mp hm
          rw [← hj', L.marked p (mem_range.mp hj)] at hu'
          have := hp j (mem_range.mp hj)
          have := L.bounds _ hi
          omega
        · rw [outside p he hm] at hu'
          have := L.bounds _ hi
          omega
  · intro hw
    have he : parent (r+b) (attach r b n x p) v = w := Fin.ext (hval.trans hw.symm)
    exact ⟨v, mem_erase.mpr ⟨hv0, mem_univ _⟩, by rw [he]⟩

end Layout
#print axioms Layout.leaf_adj_iff
#print axioms Layout.graceful_iff
end StarCore
