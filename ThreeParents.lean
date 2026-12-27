module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.FinCases

/-!
# 三个父节点可以同时改接，但任意两个都无法先动

固定顶点标号和路径 0–7–1–3–2，只改接 4、6、5 这三片叶子。
在初始状态下，即使允许用 0 到 7 中任意两个标号作候选父节点，
也没有保持全部边差的非平凡改接。同时换三个父节点则可以。
-/

@[expose] public section

namespace ThreeParents

open SimpleGraph

abbrev V := Fin 8

def edges (p q r : V) : Finset (Sym2 V) :=
  {s(0,7), s(7,1), s(1,3), s(3,2), s(4,p), s(6,q), s(5,r)}

abbrev tree (p q r : V) := fromEdgeSet (↑(edges p q r) : Set (Sym2 V))

def lengthOf (e : Sym2 V) : ℕ :=
  e.lift ⟨fun u v => ((u.val : ℤ) - v.val).natAbs,
    fun u v => by
      show ((u.val : ℤ) - v.val).natAbs = ((v.val : ℤ) - u.val).natAbs
      rw [← Int.natAbs_neg, neg_sub]⟩

/-- 以顶点原标号为证人，核验树、单射、范围和差集。 -/
def Certificate (G : SimpleGraph V) [Fintype G.edgeSet] : Prop :=
  G.IsTree ∧ Function.Injective (Fin.val : V → ℕ) ∧
  (∀ v : V, v.val ≤ G.edgeFinset.card) ∧
  G.edgeFinset.image lengthOf = Finset.Icc 1 G.edgeFinset.card

set_option maxHeartbeats 900000 in
private lemma certify (p q r : V)
    (hp : p = 0 ∨ p = 1) (hq : q = 1 ∨ q = 2) (hr : r = 2 ∨ r = 0)
    (hdiag : ∀ e ∈ edges p q r, ¬e.IsDiag)
    (hc : (edges p q r).card = 7)
    (hL : (edges p q r).image lengthOf = Finset.Icc 1 7) :
    Certificate (tree p q r) := by
  let G := tree p q r
  have he : G.edgeFinset = edges p q r := by
    ext e
    rw [mem_edgeFinset, edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, hdiag e h⟩⟩
  have card : G.edgeFinset.card = 7 := (congrArg Finset.card he).trans hc
  refine ⟨?_, Fin.val_injective, ?_, ?_⟩
  · rw [isTree_iff_connected_and_card]
    refine ⟨?_, ?_⟩
    · rw [connected_iff_exists_forall_reachable]
      have step (x y : V) (h : s(x,y) ∈ edges p q r) : G.Reachable x y := by
        have hadj : G.Adj x y := by
          rw [← mem_edgeSet, ← mem_edgeFinset, he]
          exact h
        exact hadj.reachable
      have v7 := step 0 7 (by simp [edges])
      have v1 := v7.trans (step 7 1 (by simp [edges]))
      have v3 := v1.trans (step 1 3 (by simp [edges]))
      have v2 := v3.trans (step 3 2 (by simp [edges]))
      have vp : G.Reachable 0 p := hp.elim (fun h => h.symm ▸ Reachable.refl _) (fun h => h.symm ▸ v1)
      have vq : G.Reachable 0 q := hq.elim (fun h => h.symm ▸ v1) (fun h => h.symm ▸ v2)
      have vr : G.Reachable 0 r := hr.elim (fun h => h.symm ▸ v2) (fun h => h.symm ▸ Reachable.refl _)
      refine ⟨0, fun w => ?_⟩
      fin_cases w
      · exact Reachable.refl _
      · exact v1
      · exact v2
      · exact v3
      · exact vp.trans (step 4 p (by simp [edges])).symm
      · exact vr.trans (step 5 r (by simp [edges])).symm
      · exact vq.trans (step 6 q (by simp [edges])).symm
      · exact v7
    · change Nat.card G.edgeSet + 1 = Nat.card V
      rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card, Nat.card_eq_fintype_card]
      decide
  · change ∀ v : V, v.val ≤ G.edgeFinset.card
    rw [card]
    exact fun v => Nat.le_of_lt_succ v.isLt
  · change G.edgeFinset.image lengthOf = Finset.Icc 1 G.edgeFinset.card
    rw [card, he, hL]

theorem before : Certificate (tree 0 1 2) := by
  apply certify <;> decide

theorem after : Certificate (tree 1 2 0) := by
  apply certify <;> decide

/-- 一步中，若改变父节点，只允许从 a 换到 b 或从 b 换到 a。 -/
def Allowed (a b old new : ℕ) : Prop :=
  old = new ∨ (old = a ∧ new = b) ∨ (old = b ∧ new = a)

/-- 核心边差为 1,2,6,7，所以三片叶子的边差必须恰为 3,4,5。 -/
def Fits (p q r : ℕ) : Prop :=
  let x := ((4 : ℤ) - p).natAbs
  let y := ((6 : ℤ) - q).natAbs
  let z := ((5 : ℤ) - r).natAbs
  3 ≤ x ∧ x ≤ 5 ∧ 3 ≤ y ∧ y ≤ 5 ∧ 3 ≤ z ∧ z ≤ 5 ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z

theorem no_first_move (a b p q r : ℕ) (hp : p ≤ 7) (hq : q ≤ 7) (hr : r ≤ 7)
    (h4 : Allowed a b 0 p) (h6 : Allowed a b 1 q) (h5 : Allowed a b 2 r)
    (h : Fits p q r) : p = 0 ∧ q = 1 ∧ r = 2 := by
  unfold Allowed at h4 h6 h5
  dsimp only [Fits] at h
  omega

private lemma fits_of_certificate (p q r : V) (h : Certificate (tree p q r)) :
    Fits p.val q.val r.val := by
  let G := tree p q r
  have hc : G.edgeFinset.card = 7 := by
    have hc := (isTree_iff_connected_and_card.mp h.1).2
    change Nat.card G.edgeSet + 1 = Nat.card V at hc
    rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card,
        show Fintype.card V = 8 by decide] at hc
    omega
  have covers (d : ℕ) (hd : 3 ≤ d ∧ d ≤ 5) :
      ((4 : ℤ) - p.val).natAbs = d ∨ ((6 : ℤ) - q.val).natAbs = d ∨
      ((5 : ℤ) - r.val).natAbs = d := by
    have hi : d ∈ G.edgeFinset.image lengthOf := by
      rw [h.2.2.2, hc, Finset.mem_Icc]
      omega
    obtain ⟨e, he, he'⟩ := Finset.mem_image.mp hi
    rw [mem_edgeFinset, edgeSet_fromEdgeSet] at he
    have hmem : e ∈ edges p q r := he.1
    simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · change 7 = d at he'
      omega
    · change 6 = d at he'
      omega
    · change 2 = d at he'
      omega
    · change 1 = d at he'
      omega
    · exact Or.inl he'
    · exact Or.inr (Or.inl he')
    · exact Or.inr (Or.inr he')
  have h3 := covers 3 (by decide)
  have h4 := covers 4 (by decide)
  have h5 := covers 5 (by decide)
  dsimp only [Fits]
  omega

/-- 直接对新图的优美标号证书应用算术引理。 -/
theorem rigid (a b : ℕ) (p q r : V) (h4 : Allowed a b 0 p.val)
    (h6 : Allowed a b 1 q.val) (h5 : Allowed a b 2 r.val)
    (h : Certificate (tree p q r)) : p = 0 ∧ q = 1 ∧ r = 2 := by
  obtain ⟨hp, hq, hr⟩ := no_first_move a b p.val q.val r.val
    (Nat.le_of_lt_succ p.isLt) (Nat.le_of_lt_succ q.isLt) (Nat.le_of_lt_succ r.isLt)
    h4 h6 h5 (fits_of_certificate p q r h)
  exact ⟨Fin.ext hp, Fin.ext hq, Fin.ext hr⟩

#print axioms before
#print axioms after
#print axioms no_first_move
#print axioms rigid

end ThreeParents
