module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Relation

/-!
# Reconfiguring perfect matchings by small changes

An induced cycle on at most B vertices per part can be switched in one
step of budget B. We prove that bounding the sizes of these cycles suffices
for connectivity, by induction on the disagreement set of two matchings.
-/

@[expose] public section

namespace MatchingBound

open Finset

def ExactlyTwo (P : ℕ → Prop) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ z, P z ↔ z = a ∨ z = b

def Regular (R : ℕ → ℕ → Prop) (X D : Finset ℕ) : Prop :=
  (∀ x ∈ X, ExactlyTwo (fun d => d ∈ D ∧ R x d)) ∧
  (∀ d ∈ D, ExactlyTwo (fun x => x ∈ X ∧ R x d))

/-- Minimal nonempty induced 2-regular bipartite graph. -/
def Cycle (R : ℕ → ℕ → Prop) (X D : Finset ℕ) : Prop :=
  D.Nonempty ∧ Regular R X D ∧
  ∀ Y ⊆ X, ∀ E ⊆ D, E.Nonempty → Regular R Y E → Y = X ∧ E = D

structure Legal (R : ℕ → ℕ → Prop) (X D : Finset ℕ) (f : ℕ → ℕ) : Prop where
  adj : ∀ x ∈ X, R x (f x)
  inj : Set.InjOn f ↑X
  onto : X.image f = D

def diff (X : Finset ℕ) (f g : ℕ → ℕ) : Finset ℕ :=
  X.filter (fun i => f i ≠ g i)

def Step (R : ℕ → ℕ → Prop) (X D : Finset ℕ) (B : ℕ) (f g : ℕ → ℕ) : Prop :=
  Legal R X D f ∧ Legal R X D g ∧ (diff X f g).card ≤ B

variable {R : ℕ → ℕ → Prop} {X D A U : Finset ℕ} {f g k : ℕ → ℕ} {B : ℕ}

private lemma image_diff (hf : Legal R X D f) (hg : Legal R X D g) :
    (diff X f g).image f = (diff X f g).image g := by
  ext d
  simp only [diff, mem_image, mem_filter]
  constructor
  · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
    have hm : f i ∈ X.image g := by rw [hg.onto, ← hf.onto]; exact mem_image_of_mem _ hi
    obtain ⟨j, hj, he⟩ := mem_image.mp hm
    refine ⟨j, ⟨hj, ?_⟩, he⟩
    intro he'
    have e := hf.inj hj hi (he'.trans he)
    exact hne (by subst j; exact he.symm)
  · rintro ⟨i, ⟨hi, hne⟩, rfl⟩
    have hm : g i ∈ X.image f := by rw [hf.onto, ← hg.onto]; exact mem_image_of_mem _ hi
    obtain ⟨j, hj, he⟩ := mem_image.mp hm
    refine ⟨j, ⟨hj, ?_⟩, he⟩
    intro he'
    have e := hg.inj hj hi (he'.symm.trans he)
    exact hne (by subst j; exact he)

/-- A smallest nonempty part closed under following k and then reversing f
is mapped onto its set of f-values, even when k need not be injective. -/
private lemma closed_part (hne : A.Nonempty) (hcl : A.image k ⊆ A.image f) :
    ∃ U ⊆ A, U.Nonempty ∧ U.image k = U.image f := by
  let C := A.powerset.filter fun U => U.Nonempty ∧ U.image k ⊆ U.image f
  have hA : A ∈ C := mem_filter.mpr ⟨mem_powerset_self _, hne, hcl⟩
  obtain ⟨U, hU, hmin⟩ := C.exists_min_image card ⟨A, hA⟩
  obtain ⟨hsub, hu, hku⟩ := mem_filter.mp hU
  refine ⟨U, mem_powerset.mp hsub, hu, subset_antisymm hku ?_⟩
  let V := U.filter fun x => f x ∈ U.image k
  have hv : V ⊆ U := filter_subset _ _
  have hvf : U.image k ⊆ V.image f := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp (hku hy)
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hi, hy⟩)
  have hvn : V.Nonempty := image_nonempty.mp ((image_nonempty.mpr hu).mono hvf)
  have hvc : V ∈ C := mem_filter.mpr
    ⟨mem_powerset.mpr (hv.trans (mem_powerset.mp hsub)), hvn,
      (image_mono k hv).trans hvf⟩
  have hvu := eq_of_subset_of_card_le hv (hmin V hvc)
  intro y hy
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
  exact (mem_filter.mp (show i ∈ V by rw [hvu]; exact hi)).2

/-- Switching on a proper closed part gives an intermediate perfect matching
provided at least one switched row agrees with the target. -/
private lemma intermediate (hf : Legal R X D f) (hU : U ⊂ diff X f g)
    (himg : U.image k = U.image f) (hadj : ∀ i ∈ U, R i (k i))
    (hag : ∃ i ∈ U, k i = g i) :
    ∃ h, Legal R X D h ∧ (diff X f h).card < (diff X f g).card ∧
      (diff X h g).card < (diff X f g).card := by
  let h : ℕ → ℕ := fun x => if x ∈ U then k x else f x
  have hx : U ⊆ X := hU.1.trans (filter_subset _ _)
  have hi : X.image h = D := by
    rw [← hf.onto]
    ext d
    constructor
    · intro hd
      obtain ⟨i, hii, rfl⟩ := mem_image.mp hd
      by_cases hu : i ∈ U
      · have hm : k i ∈ U.image f := by rw [← himg]; exact mem_image_of_mem _ hu
        simpa [h, hu] using (image_mono f hx hm)
      · exact mem_image.mpr ⟨i, hii, by simp [h, hu]⟩
    · intro hd
      obtain ⟨i, hii, rfl⟩ := mem_image.mp hd
      by_cases hu : i ∈ U
      · have hm : f i ∈ U.image k := by rw [himg]; exact mem_image_of_mem _ hu
        obtain ⟨j, hj, he⟩ := mem_image.mp hm
        exact mem_image.mpr ⟨j, hx hj, by simpa [h, hj] using he⟩
      · exact mem_image.mpr ⟨i, hii, by simp [h, hu]⟩
  refine ⟨h, ⟨?_, ?_, hi⟩, ?_, ?_⟩
  · intro x hxx
    by_cases hu : x ∈ U
    · simpa [h, hu] using hadj x hu
    · simpa [h, hu] using hf.adj x hxx
  · apply card_image_iff.mp
    rw [hi, ← hf.onto, card_image_iff.mpr hf.inj]
  · apply lt_of_le_of_lt _ (card_lt_card hU)
    apply card_le_card
    intro x hm
    by_contra hu
    exact (mem_filter.mp hm).2 (by simp [h, hu])
  · apply card_lt_card
    have hsub : diff X h g ⊆ diff X f g := by
      intro x hm
      by_cases hu : x ∈ U
      · exact hU.1 hu
      · simpa [diff, h, hu] using hm
    apply (ssubset_iff_of_subset hsub).mpr
    obtain ⟨i, hiu, he⟩ := hag
    exact ⟨i, hU.1 hiu, by simp [diff, h, hiu, he]⟩

private def Atomic (R : ℕ → ℕ → Prop) (X D : Finset ℕ) (f g : ℕ → ℕ) : Prop :=
  ¬ ∃ h, Legal R X D h ∧ (diff X f h).card < (diff X f g).card ∧
    (diff X h g).card < (diff X f g).card

/-- A chord at u would reroute one row of g to a function k omitting g u.
A smallest closed part of k must be proper, and has at least two rows. -/
private lemma chordless (hf : Legal R X D f) (hg : Legal R X D g) (ha : Atomic R X D f g)
    {u d : ℕ} (hu : u ∈ diff X f g) (hd : d ∈ (diff X f g).image f) (hr : R u d) :
    d = f u ∨ d = g u := by
  by_contra h
  have hn := not_or.mp h
  let k := fun i => if i = u then d else g i
  have sub : (diff X f g).image k ⊆ (diff X f g).image f := by
    intro y hy
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hy
    by_cases he : i = u
    · simpa [k, he] using hd
    · rw [image_diff hf hg]
      exact mem_image.mpr ⟨i, hi, by simp [k, he]⟩
  obtain ⟨U, hU, hne, he⟩ := closed_part ⟨u, hu⟩ sub
  have proper : U ⊂ diff X f g := by
    apply (ssubset_iff_of_subset hU).mpr
    by_contra H
    have heq : U = diff X f g := subset_antisymm hU (by
      intro i hi
      by_contra hn'
      exact H ⟨i, hi, hn'⟩)
    subst U
    have hm : g u ∈ (diff X f g).image k := by
      rw [he, image_diff hf hg]
      exact mem_image_of_mem _ hu
    obtain ⟨i, hi, hki⟩ := mem_image.mp hm
    by_cases hiu : i = u
    · exact hn.2 (by simpa [k, hiu] using hki)
    · exact hiu (hg.inj (mem_filter.mp hi).1 (mem_filter.mp hu).1 (by simpa [k, hiu] using hki))
  apply ha
  apply intermediate hf proper he
  · intro i hi
    by_cases hiu : i = u
    · simpa [k, hiu] using hr
    · simpa [k, hiu] using hg.adj i (mem_filter.mp (hU hi)).1
  · obtain ⟨i, hi⟩ := hne
    by_cases hiu : i = u
    · subst i
      have hm : d ∈ U.image f := by
        rw [← he]
        exact mem_image.mpr ⟨u, hi, by simp [k]⟩
      obtain ⟨j, hj, hjd⟩ := mem_image.mp hm
      have hju : j ≠ u := fun hj' => hn.1 (hj' ▸ hjd.symm)
      exact ⟨j, hj, by simp [k, hju]⟩
    · exact ⟨i, hi, by simp [k, hiu]⟩

private lemma regular (hf : Legal R X D f) (hg : Legal R X D g) (ha : Atomic R X D f g) :
    Regular R (diff X f g) ((diff X f g).image f) := by
  constructor
  · intro x hx
    refine ⟨f x, g x, (mem_filter.mp hx).2, fun z => ⟨fun hz =>
      chordless hf hg ha hx hz.1 hz.2, ?_⟩⟩
    rintro (rfl | rfl)
    · exact ⟨mem_image_of_mem _ hx, hf.adj _ (mem_filter.mp hx).1⟩
    · rw [image_diff hf hg]
      exact ⟨mem_image_of_mem _ hx, hg.adj _ (mem_filter.mp hx).1⟩
  · intro d hd
    have hd' := hd
    rw [image_diff hf hg] at hd'
    obtain ⟨a, ha', hfa⟩ := mem_image.mp hd
    obtain ⟨b, hb', hgb⟩ := mem_image.mp hd'
    refine ⟨a, b, ?_, fun z => ⟨?_, ?_⟩⟩
    · intro he
      subst b
      exact (mem_filter.mp ha').2 (hfa.trans hgb.symm)
    · rintro ⟨hz, hr⟩
      rcases chordless hf hg ha hz hd hr with h | h
      · exact Or.inl (hf.inj (mem_filter.mp hz).1 (mem_filter.mp ha').1 (h.symm.trans hfa.symm))
      · exact Or.inr (hg.inj (mem_filter.mp hz).1 (mem_filter.mp hb').1 (h.symm.trans hgb.symm))
    · rintro (rfl | rfl)
      · exact ⟨ha', hfa ▸ hf.adj _ (mem_filter.mp ha').1⟩
      · exact ⟨hb', hgb ▸ hg.adj _ (mem_filter.mp hb').1⟩

private lemma same_two {P Q : ℕ → Prop} (hp : ExactlyTwo P) (hq : ExactlyTwo Q)
    (hs : ∀ x, P x → Q x) (x : ℕ) (hx : Q x) : P x := by
  obtain ⟨a, b, hab, h1⟩ := hp
  obtain ⟨c, d, hcd, h2⟩ := hq
  have ha := (h2 a).mp (hs _ ((h1 a).mpr (Or.inl rfl)))
  have hb := (h2 b).mp (hs _ ((h1 b).mpr (Or.inr rfl)))
  have hc := (h2 x).mp hx
  apply (h1 x).mpr
  omega

private lemma cycle_of_atomic (hf : Legal R X D f) (hg : Legal R X D g)
    (ha : Atomic R X D f g) (hne : (diff X f g).Nonempty) :
    Cycle R (diff X f g) ((diff X f g).image f) := by
  have reg := regular hf hg ha
  refine ⟨image_nonempty.mpr hne, reg, ?_⟩
  intro Y hY E hE ne rg
  have hrow (x : ℕ) (hx : x ∈ Y) (d : ℕ) (hd : d ∈ (diff X f g).image f)
      (hr : R x d) : d ∈ E :=
    (same_two (rg.1 _ hx) (reg.1 _ (hY hx))
      (fun _ h => ⟨hE h.1, h.2⟩) d ⟨hd, hr⟩).1
  have hcol (d : ℕ) (hd : d ∈ E) (x : ℕ) (hx : x ∈ diff X f g)
      (hr : R x d) : x ∈ Y :=
    (same_two (rg.2 _ hd) (reg.2 _ (hE hd))
      (fun _ h => ⟨hY h.1, h.2⟩) x ⟨hx, hr⟩).1
  have hfe : Y.image f = E := by
    ext d
    constructor
    · intro hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      exact hrow x hx _ (mem_image_of_mem _ (hY hx)) (hf.adj _ (mem_filter.mp (hY hx)).1)
    · intro hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp (hE hd)
      exact mem_image_of_mem _ (hcol _ hd _ hx (hf.adj _ (mem_filter.mp hx).1))
  have hge : Y.image g = E := by
    ext d
    constructor
    · intro hd
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hd
      apply hrow x hx _ _ (hg.adj _ (mem_filter.mp (hY hx)).1)
      rw [image_diff hf hg]
      exact mem_image_of_mem _ (hY hx)
    · intro hd
      have hm := hE hd
      rw [image_diff hf hg] at hm
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
      exact mem_image_of_mem _ (hcol _ hd _ hx (hg.adj _ (mem_filter.mp hx).1))
  have yeq : Y = diff X f g := by
    apply subset_antisymm hY
    by_contra h
    have hn : Y.Nonempty := image_nonempty.mp (hfe.symm ▸ ne)
    obtain ⟨i, hi⟩ := hn
    exact ha (intermediate hf ⟨hY, h⟩ (hge.trans hfe.symm)
      (fun x hx => hg.adj x (mem_filter.mp (hY hx)).1) ⟨i, hi, rfl⟩)
  exact ⟨yeq, by rw [← yeq, hfe]⟩

/-- If every induced cycle uses at most B rows, any two legal assignments
are connected by legal steps changing at most B rows at a time. -/
theorem reachable (bound : ∀ Y ⊆ X, ∀ E ⊆ D, Cycle R Y E → Y.card ≤ B)
    (hf : Legal R X D f) (hg : Legal R X D g) :
    Relation.ReflTransGen (Step R X D B) f g := by
  classical
  suffices ∀ m : ℕ, ∀ u v : ℕ → ℕ, Legal R X D u → Legal R X D v →
      (diff X u v).card = m → Relation.ReflTransGen (Step R X D B) u v from
    this _ f g hf hg rfl
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro u v hu hv he
    by_cases ha : Atomic R X D u v
    · apply Relation.ReflTransGen.single
      refine ⟨hu, hv, ?_⟩
      by_cases hn : (diff X u v).Nonempty
      · have hs : diff X u v ⊆ X := filter_subset _ _
        apply bound _ hs _ _ (cycle_of_atomic hu hv ha hn)
        rw [← hu.onto]
        exact image_mono _ hs
      · simp [Finset.not_nonempty_iff_eq_empty.mp hn]
    · obtain ⟨w, hw, h1, h2⟩ := not_not.mp ha
      exact (ih _ (h1.trans_eq he) u w hu hw rfl).trans (ih _ (h2.trans_eq he) w v hw hv rfl)

#print axioms reachable

end MatchingBound
