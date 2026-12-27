module

public import FoldCard
public import FoldResidue

/-!
# Two distinct residue classes in a short interval

With offsets 0,g,3g the short interval contains up to twelve columns.
Each residue class misses at least one of its top five. If both classes
attain this maximum, the two central columns cannot both occur.
For offsets 0,2g,3g the shorter interval has two disjoint forbidden triples.
-/

@[expose] public section

namespace Folded

open MatchingBound Finset

variable {g u r p q : ℕ} {X D : Finset ℕ}

private lemma other {P : ℕ → Prop} (h : ExactlyTwo P) (a : ℕ) :
    ∃ b, P b ∧ b ≠ a := by
  obtain ⟨v,w,hvw,h⟩ := h
  by_cases hv : v = a
  · exact ⟨w,(h w).mpr (.inr rfl), by omega⟩
  · exact ⟨v,(h v).mpr (.inl rfl),hv⟩

/-- A selected row cannot use three distinct selected columns. -/
private lemma no_three (hc : Cycle (edge p q) X D) {x a b c : ℕ}
    (hx : x ∈ X) (ha : a ∈ D) (hb : b ∈ D) (hcc : c ∈ D)
    (h1 : x = a) (h2 : dist x p = b) (h3 : dist x q = c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False := by
  obtain ⟨v,w,_,h⟩ := hc.2.1.1 x hx
  have := (h a).mp ⟨ha, .inl h1⟩
  have := (h b).mp ⟨hb, .inr (.inl h2)⟩
  have := (h c).mp ⟨hcc, .inr (.inr h3)⟩
  omega

/-- Far enough up, column d must use row d itself. Its neighbor d+q
can reach no other column below the indicated cutoff. -/
private lemma high_row (hc : Cycle (edge p q) X D) {d : ℕ}
    (hp : p < q) (hd : d ∈ D) (h : q < d) (cut : ∀ e ∈ D, e < d+q-p) :
    d ∈ X := by
  obtain ⟨x,⟨hx,hxd⟩,hne⟩ := other (hc.2.1.2 d hd) (d+p)
  obtain ⟨e,⟨he,hxe⟩,hne'⟩ := other (hc.2.1.1 x hx) d
  have := cut e he
  unfold edge dist at hxd hxe
  have : x = d := by omega
  exact this ▸ hx

private lemma center (hc : Cycle (edge g (3*g)) X D)
    (hr : 0 < r) (ht : 2*r < g) (a : r ∈ D) (b : g-r ∈ D)
    (c : g+r ∈ D) (d : 2*g-r ∈ D) (e : 2*g+r ∈ D) : False := by
  obtain ⟨x,⟨hx,hx'⟩,hne⟩ := other (hc.2.1.2 _ c) (4*g+r)
  unfold edge dist at hx'
  rcases (show x = g+r ∨ x = 2*g+r ∨ x = 2*g-r by omega) with h|h|h
  · exact no_three hc hx c a d h (by unfold dist; omega) (by unfold dist; omega)
      (by omega) (by omega) (by omega)
  · exact no_three hc hx e c b h (by unfold dist; omega) (by unfold dist; omega)
      (by omega) (by omega) (by omega)
  · exact no_three hc hx d b c h (by unfold dist; omega) (by unfold dist; omega)
      (by omega) (by omega) (by omega)

private def part (D : Finset ℕ) (g u : ℕ) : Finset ℕ :=
  D.filter fun d => d % g = u

private lemma cover (hg : 0 < g) (hu : u < g)
    (hd : ∀ d ∈ D, d < 6*g) :
    part D g u ⊆ {u,g+u,2*g+u,3*g+u,4*g+u,5*g+u} := by
  intro d h
  obtain ⟨hD,hmod⟩ := mem_filter.mp h
  have hq : d/g < 6 := (Nat.div_lt_iff_lt_mul hg).mpr (hd d hD)
  have eq := Nat.mod_add_div d g
  rw [hmod] at eq
  simp only [mem_insert, mem_singleton]
  generalize d/g = k at hq eq
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega)
    with h|h|h|h|h|h <;> rw [h] at eq <;> omega

private lemma size3 {S : Finset ℕ} {a b c : ℕ} (h : S ⊆ {a,b,c}) : S.card ≤ 3 := by
  have h1 := card_le_card h
  have h2 := card_insert_le a ({b,c} : Finset ℕ)
  have h3 := card_insert_le b ({c} : Finset ℕ)
  rw [card_singleton] at h3
  omega

private lemma size4 {S : Finset ℕ} {a b c d : ℕ} (h : S ⊆ {a,b,c,d}) : S.card ≤ 4 := by
  have h1 := card_le_card h
  have h2 := card_insert_le a ({b,c,d} : Finset ℕ)
  have h3 := size3 (S := {b,c,d}) (a := b) (b := c) (c := d) (Subset.refl _)
  omega

private lemma block1 (hg : 0 < g) (hc : Cycle (edge g (3*g)) X D)
    (hd : ∀ d ∈ D, d < 6*g) (hu : u < g) :
    (part D g u).card ≤ 5 ∧
    ((part D g u).card = 5 → u ∈ D ∧ g+u ∈ D ∧ 2*g+u ∈ D) := by
  have sub := cover hg hu hd
  by_cases hm : 4*g+u ∈ D
  · have h4 := high_row hc (by omega) hm (by omega)
      (fun e he => by have := hd e he; omega)
    have first : g+u ∉ D ∨ 3*g+u ∉ D := by
      by_cases h : g+u ∈ D
      · exact .inr (fun h' => no_three hc h4 hm h' h rfl (by unfold dist; omega)
          (by unfold dist; omega) (by omega) (by omega) (by omega))
      exact .inl h
    have second : 2*g+u ∉ D ∨ 5*g+u ∉ D := by
      by_cases h : 5*g+u ∈ D
      · have h5 := high_row hc (by omega) h (by omega)
          (fun e he => by have := hd e he; omega)
        exact .inl (fun h' => no_three hc h5 h hm h' rfl (by unfold dist; omega)
          (by unfold dist; omega) (by omega) (by omega) (by omega))
      exact .inr h
    have bound : (part D g u).card ≤ 4 := by
      rcases first with f|f <;> rcases second with s|s
      · apply size4 (a:=u) (b:=3*g+u) (c:=4*g+u) (d:=5*g+u)
        intro z h
        have := sub h
        have hz : z ∈ D := (mem_filter.mp h).1
        simp only [mem_insert, mem_singleton] at this ⊢
        grind
      · apply size4 (a:=u) (b:=2*g+u) (c:=3*g+u) (d:=4*g+u)
        intro z h
        have := sub h
        have hz : z ∈ D := (mem_filter.mp h).1
        simp only [mem_insert, mem_singleton] at this ⊢
        grind
      · apply size4 (a:=u) (b:=g+u) (c:=4*g+u) (d:=5*g+u)
        intro z h
        have := sub h
        have hz : z ∈ D := (mem_filter.mp h).1
        simp only [mem_insert, mem_singleton] at this ⊢
        grind
      · apply size4 (a:=u) (b:=g+u) (c:=2*g+u) (d:=4*g+u)
        intro z h
        have := sub h
        have hz : z ∈ D := (mem_filter.mp h).1
        simp only [mem_insert, mem_singleton] at this ⊢
        grind
    exact ⟨by omega,fun h => by omega⟩
  let S : Finset ℕ := {u,g+u,2*g+u,3*g+u,5*g+u}
  have hs : part D g u ⊆ S := by
    intro z h
    have := sub h
    have hz : z ∈ D := (mem_filter.mp h).1
    simp only [S, mem_insert, mem_singleton] at this ⊢
    grind
  have hc4 := size4 (S:={g+u,2*g+u,3*g+u,5*g+u}) (a:=g+u) (b:=2*g+u)
    (c:=3*g+u) (d:=5*g+u) (Subset.refl _)
  have hs5 : S.card ≤ 5 := (card_insert_le _ _).trans (Nat.succ_le_succ hc4)
  refine ⟨(card_le_card hs).trans hs5, fun he => ?_⟩
  have hsD : S ⊆ D := (eq_of_subset_of_card_le hs (by omega)) ▸
    (show part D g u ⊆ D from filter_subset _ _)
  exact ⟨hsD (by simp [S]),hsD (by simp [S]),hsD (by simp [S])⟩

private lemma block2 (hg : 0 < g) (hc : Cycle (edge (2*g) (3*g)) X D)
    (hd : ∀ d ∈ D, d < 5*g) (hu : u < g) :
    (part D g u).card ≤ 4 := by
  have sub := cover hg hu (D:=D) (fun d h => by have := hd d h; omega)
  have s (z : ℕ) (h : z ∈ part D g u) :
      z = u ∨ z = g+u ∨ z = 2*g+u ∨ z = 3*g+u ∨ z = 4*g+u := by
    have h' := sub h
    have hz := hd z (mem_filter.mp h).1
    simp only [mem_insert, mem_singleton] at h'
    omega
  by_cases h4 : 4*g+u ∈ D
  · have h := high_row hc (by omega) h4 (by omega) (fun e he => by have := hd e he; omega)
    by_cases h2 : 2*g+u ∈ D
    · have h1 : g+u ∉ D := fun hh => no_three hc h h4 h2 hh rfl (by unfold dist; omega)
          (by unfold dist; omega) (by omega) (by omega) (by omega)
      apply size4 (a:=u) (b:=2*g+u) (c:=3*g+u) (d:=4*g+u)
      intro z hz
      have hz' : z ∈ D := (mem_filter.mp hz).1
      have := s z hz
      simp only [mem_insert, mem_singleton]
      grind
    · apply size4 (a:=u) (b:=g+u) (c:=3*g+u) (d:=4*g+u)
      intro z hz
      have hz' : z ∈ D := (mem_filter.mp hz).1
      have := s z hz
      simp only [mem_insert, mem_singleton]
      grind
  · apply size4 (a:=u) (b:=g+u) (c:=2*g+u) (d:=3*g+u)
    intro z hz
    have hz' : z ∈ D := (mem_filter.mp hz).1
    have := s z hz
    simp only [mem_insert, mem_singleton]
    grind

private lemma split (hr : ∀ d ∈ D, d % g = r ∨ d % g = g-r) :
    D.card ≤ (part D g r).card + (part D g (g-r)).card := by
  have h : D ⊆ part D g r ∪ part D g (g-r) := by
    intro d hd
    rcases hr d hd with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hd,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,h⟩)
  exact (card_le_card h).trans (card_union_le _ _)

private lemma separate (hg : 0 < g) (ht : 2*r ≤ g)
    (hr : ∀ d ∈ D, d % g = r ∨ d % g = g-r) (hd : ∀ d ∈ D, d < 6*g) :
    D.card ≤ 6 ∨ (0 < r ∧ 2*r < g) := by
  by_cases h : 0 < r ∧ 2*r < g
  · exact .inr h
  left
  apply single_bound (r:=r) hg hd
  intro d h'
  have := hr d h'
  have := Nat.mod_lt d hg
  omega

/-- The two five-column bounds cannot simultaneously be attained. -/
theorem middle_one (hg : 0 < g) (hc : Cycle (edge g (3*g)) X D)
    (hd : ∀ d ∈ D, d < 6*g) : X.card ≤ 9 := by
  rw [card_eq hc]
  obtain ⟨r,ht,hr,_⟩ := residue hg (dvd_refl g) (dvd_mul_left g 3) hc
  rcases separate hg ht hr hd with h|⟨hr0,ht'⟩
  · omega
  have sum := split hr
  obtain ⟨h₁,full₁⟩ := block1 hg hc hd (show r < g by omega)
  obtain ⟨h₂,full₂⟩ := block1 hg hc hd (show g-r < g by omega)
  by_contra! hh
  obtain ⟨a,c,e⟩ := full₁ (by omega)
  obtain ⟨b,d,_⟩ := full₂ (by omega)
  rw [show g+(g-r) = 2*g-r by omega] at d
  exact center hc hr0 ht' a b c d e

theorem middle_two (hg : 0 < g) (hc : Cycle (edge (2*g) (3*g)) X D)
    (hd : ∀ d ∈ D, d < 5*g) : X.card ≤ 8 := by
  rw [card_eq hc]
  obtain ⟨r,ht,hr,_⟩ := residue hg (dvd_mul_left g 2) (dvd_mul_left g 3) hc
  rcases separate hg ht hr (fun d h => by have := hd d h; omega) with h|⟨hr0,ht'⟩
  · omega
  exact (split hr).trans (Nat.add_le_add (block2 hg hc hd (by omega))
    (block2 hg hc hd (by omega)))

#print axioms middle_one
#print axioms middle_two

end Folded
