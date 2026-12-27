module

public import Menu

/-!
# Equally spaced parent labels

For the menu 0, g, …, ng, lengths fall into residue pairs {r, -r} modulo g.
Within a pair, put one residue on the positive side of a line and the other
on its negative side. Each row then sees an interval. A row with smallest
right endpoint forces a square in any induced cycle.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound

/-- The n+1 equally spaced parent labels starting at zero. -/
def ap (g n : ℕ) := (Finset.range (n+1)).image (fun i => i*g)

private lemma mem_ap {g n a : ℕ} (hg : 0 < g) :
    a ∈ ap g n ↔ g ∣ a ∧ a ≤ n*g := by
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact ⟨dvd_mul_left _ _,Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (mem_range.mp hi))⟩
  · rintro ⟨ha,hb⟩
    have hd := Nat.div_mul_cancel ha
    exact mem_image.mpr ⟨a / g,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.le_of_mul_le_mul_right (hd.symm ▸ hb) hg)),hd⟩

private lemma mod_sum {g x d : ℕ} (hg : 0 < g) :
    g ∣ x + d ↔ x % g + d % g = 0 ∨ x % g + d % g = g := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
  have hx := Nat.mod_lt x hg
  have hd := Nat.mod_lt d hg
  rcases lt_or_ge (x % g + d % g) g with hl | hl
  · rw [Nat.mod_eq_of_lt hl]
    omega
  · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma ap_cases {g n x d : ℕ} (hg : 0 < g) :
    edge (ap g n) x d ↔
      (d % g = x % g ∧ d ≤ x ∧ x ≤ d + n*g) ∨
      ((x % g + d % g = 0 ∨ x % g + d % g = g) ∧ x + d ≤ n*g) := by
  rw [← mod_sum hg]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨hga,hle⟩ := (mem_ap hg).mp ha
    unfold Folded.dist at he
    rcases (show x = d + a ∨ a = x + d by omega) with H | H
    · refine Or.inl ⟨?_,by omega,by omega⟩
      rw [H, Nat.add_mod, Nat.mod_eq_zero_of_dvd hga, Nat.add_zero, Nat.mod_mod]
    · subst a
      exact Or.inr ⟨hga,hle⟩
  · rintro (⟨hmod,hd,hle⟩ | ⟨hgd,hle⟩)
    · exact ⟨x-d,(mem_ap hg).mpr ⟨(Nat.modEq_iff_dvd' hd).mp hmod,by omega⟩,
        by unfold Folded.dist; omega⟩
    · exact ⟨x+d,(mem_ap hg).mpr ⟨hgd,hle⟩,by unfold Folded.dist; omega⟩

private def fiber (g x : ℕ) := min (x % g) (g - x % g)
private def coord (g d : ℕ) : ℤ := if 2*(d % g) ≤ g then d else -(d : ℤ)
private def leftEnd (g n x : ℕ) : ℤ :=
  if 2*(x % g) ≤ g then (x : ℤ) - ↑(n*g) else -(x : ℤ)
private def rightEnd (g n x : ℕ) : ℤ :=
  if x % g = 0 ∨ 2*(x % g) = g then max (x : ℤ) (↑(n*g) - (x : ℤ))
  else if 2*(x % g) ≤ g then x else ↑(n*g) - (x : ℤ)

/-- In a self-opposite residue class the two intervals coalesce. In all
other classes the sign of the length records which residue it occupies. -/
private lemma ap_interval {g n x d : ℕ} (hg : 0 < g) :
    edge (ap g n) x d ↔ fiber g x = fiber g d ∧
      leftEnd g n x ≤ coord g d ∧ coord g d ≤ rightEnd g n x := by
  rw [ap_cases hg]
  have hx := Nat.mod_lt x hg
  have hd := Nat.mod_lt d hg
  unfold fiber coord leftEnd rightEnd
  split_ifs <;> omega

private lemma pair_degree {a b : ℕ} {P : ℕ → Prop} (hne : a ≠ b) (ha : P a) (hb : P b) :
    ExactlyTwo (fun z => z ∈ ({a,b} : Finset ℕ) ∧ P z) := by
  refine ⟨a,b,hne,fun z => ?_⟩
  simp only [mem_insert, mem_singleton]
  exact ⟨And.left,fun e => ⟨e, e.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)⟩⟩

private lemma another {P : ℕ → Prop} (h : ExactlyTwo P) (x : ℕ) :
    ∃ y, P y ∧ x ≠ y := by
  obtain ⟨a,b,hab,he⟩ := h
  by_cases hx : x = a
  · exact ⟨b,(he b).mpr (.inr rfl),hx.symm ▸ hab⟩
  · exact ⟨a,(he a).mpr (.inl rfl),hx⟩

/-- The interval property within each fiber forces every minimal nonempty
induced 2-regular pair to be a square. -/
theorem interval_square {R : ℕ → ℕ → Prop} {X D : Finset ℕ}
    (key : ℕ → ℕ) (pos lo hi : ℕ → ℤ)
    (h : ∀ x d, R x d ↔ key x = key d ∧ lo x ≤ pos d ∧ pos d ≤ hi x)
    (hc : Cycle R X D) : X.card = 2 := by
  obtain ⟨t,ht⟩ := hc.1
  obtain ⟨u,⟨hu,_⟩,_⟩ := another (hc.2.1.2 t ht) 0
  obtain ⟨x,hx,hmin⟩ := X.exists_min_image hi ⟨u,hu⟩
  have close (d e : ℕ) (hde : d ≠ e) (hd : d ∈ D ∧ R x d) (he : e ∈ D ∧ R x e)
      (hle : pos d ≤ pos e) : X.card = 2 := by
    obtain ⟨y,⟨hy,hyd⟩,hxy⟩ := another (hc.2.1.2 d hd.1) x
    obtain ⟨hkd,hld,_⟩ := (h _ _).mp hyd
    obtain ⟨hke,_,hue⟩ := (h _ _).mp he.2
    have hye : R y e := (h _ _).mpr
      ⟨hkd.trans (((h _ _).mp hd.2).1.symm.trans hke),hld.trans hle,hue.trans (hmin y hy)⟩
    have hr : Regular R {x,y} {d,e} := by
      constructor
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact pair_degree hde hd.2 he.2
        · exact pair_degree hde hyd hye
      · intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact pair_degree hxy hd.2 hyd
        · exact pair_degree hxy he.2 hye
    have H := hc.2.2 _ (by simp [insert_subset_iff,hx,hy]) _
      (by simp [insert_subset_iff,hd.1,he.1]) (by simp) hr
    rw [← H.1]
    simp [hxy]
  obtain ⟨d,e,hde,H⟩ := hc.2.1.1 x hx
  have hd := (H d).mpr (.inl rfl)
  have he := (H e).mpr (.inr rfl)
  rcases le_total (pos d) (pos e) with hl | hl
  · exact close d e hde hd he hl
  · exact close e d hde.symm he hd hl

/-- The bound holds for any number of equally spaced parents starting at
zero, with no restrictions on the positions of the leaf labels. -/
theorem ap_bound {g n : ℕ} (hg : 0 < g) : Bound (edge (ap g n)) (Row (ap g n)) 2 := by
  intro X D _ hc
  exact (interval_square (fiber g) (coord g) (leftEnd g n) (rightEnd g n)
    (fun _ _ => ap_interval hg) hc).le

#print axioms interval_square
#print axioms ap_bound

end Menu
