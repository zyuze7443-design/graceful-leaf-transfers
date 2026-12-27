module

public import SmallMoves

/-!
# Small normalized spans

In a chordless cycle, both vertex classes belong to a single residue class
modulo gcd(p,q). Dividing coordinates by this gcd preserves all incidences.
A reflection converts normalized offsets {0,2,3} to {0,1,3}.
-/

@[expose] public section

namespace Normalized

open Finset MatchingBound

def edge (p q x d : ℕ) : Prop := x = d ∨ x = d + p ∨ x = d + q

variable {R S : ℕ → ℕ → Prop} {X D : Finset ℕ} {f g : ℕ → ℕ}

private lemma map_degree {P Q : ℕ → Prop} (hf : Set.InjOn f ↑X)
    (he : ∀ x ∈ X, P x ↔ Q (f x)) :
    ExactlyTwo (fun y => y ∈ X.image f ∧ Q y) ↔ ExactlyTwo (fun x => x ∈ X ∧ P x) := by
  constructor
  · rintro ⟨a,b,hab,h⟩
    obtain ⟨ha,qa⟩ := (h a).mpr (.inl rfl)
    obtain ⟨hb,qb⟩ := (h b).mpr (.inr rfl)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    refine ⟨u,v,fun huv => hab (congrArg f huv),fun x => ?_⟩
    constructor
    · rintro ⟨hx,hp⟩
      exact ((h _).mp ⟨mem_image_of_mem f hx,(he x hx).mp hp⟩).imp (hf hx hu) (hf hx hv)
    · rintro (rfl | rfl)
      · exact ⟨hu,(he _ hu).mpr qa⟩
      · exact ⟨hv,(he _ hv).mpr qb⟩
  · rintro ⟨a,b,hab,h⟩
    obtain ⟨ha,pa⟩ := (h a).mpr (.inl rfl)
    obtain ⟨hb,pb⟩ := (h b).mpr (.inr rfl)
    refine ⟨f a,f b,fun e => hab (hf ha hb e),fun y => ?_⟩
    constructor
    · rintro ⟨hy,hq⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact ((h _).mp ⟨hx,(he x hx).mpr hq⟩).imp (congrArg f) (congrArg f)
    · rintro (rfl | rfl)
      · exact ⟨mem_image_of_mem f ha,(he _ ha).mp pa⟩
      · exact ⟨mem_image_of_mem f hb,(he _ hb).mp pb⟩

private lemma map_regular (hf : Set.InjOn f ↑X) (hg : Set.InjOn g ↑D)
    (he : ∀ x ∈ X, ∀ d ∈ D, R x d ↔ S (f x) (g d)) :
    Regular S (X.image f) (D.image g) ↔ Regular R X D := by
  simp only [Regular, forall_mem_image]
  apply and_congr
  · exact forall_congr' fun x => forall_congr' fun hx => map_degree hg (he _ hx)
  · exact forall_congr' fun d => forall_congr' fun hd => map_degree hf (fun x hx => he _ hx _ hd)

private lemma map_cycle (h : Cycle R X D) (hf : Set.InjOn f ↑X) (hg : Set.InjOn g ↑D)
    (he : ∀ x ∈ X, ∀ d ∈ D, R x d ↔ S (f x) (g d)) :
    Cycle S (X.image f) (D.image g) := by
  refine ⟨image_nonempty.mpr h.1,(map_regular hf hg he).mpr h.2.1,?_⟩
  intro Y hY E hE hne hreg
  obtain ⟨U,hU,rfl⟩ := subset_image_iff.mp hY
  obtain ⟨V,hV,rfl⟩ := subset_image_iff.mp hE
  have hreg' : Regular R U V :=
    (map_regular (hf.mono (show (↑U : Set ℕ) ⊆ X from hU))
      (hg.mono (show (↑V : Set ℕ) ⊆ D from hV))
      (fun x hx d hd => he x (hU hx) d (hV hd))).mp hreg
  obtain ⟨rfl,rfl⟩ := h.2.2 U hU V hV (image_nonempty.mp hne) hreg'
  exact ⟨rfl,rfl⟩

/-- Every invariant of edges is constant on a minimal regular pair. -/
private lemma invariant (h : Cycle R X D) (w : ℕ → ℕ)
    (hw : ∀ x d, R x d → w x = w d) :
    ∃ r, (∀ x ∈ X, w x = r) ∧ (∀ d ∈ D, w d = r) := by
  obtain ⟨d₀,hd₀⟩ := h.1
  let U := X.filter fun x => w x = w d₀
  let V := D.filter fun d => w d = w d₀
  have hv : V.Nonempty := ⟨d₀,mem_filter.mpr ⟨hd₀,rfl⟩⟩
  have hr : Regular R U V := by
    constructor
    · intro x hx
      obtain ⟨hX,hex⟩ := mem_filter.mp hx
      have he : (fun d => d ∈ V ∧ R x d) = (fun d => d ∈ D ∧ R x d) := by
        funext d
        apply propext
        simp only [V, mem_filter]
        exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,
          fun h' => ⟨⟨h'.1,(hw _ _ h'.2).symm.trans hex⟩,h'.2⟩⟩
      rw [he]
      exact h.2.1.1 _ hX
    · intro d hd
      obtain ⟨hD,hed⟩ := mem_filter.mp hd
      have he : (fun x => x ∈ U ∧ R x d) = (fun x => x ∈ X ∧ R x d) := by
        funext x
        apply propext
        simp only [U, mem_filter]
        exact ⟨fun h' => ⟨h'.1.1,h'.2⟩,fun h' => ⟨⟨h'.1,(hw _ _ h'.2).trans hed⟩,h'.2⟩⟩
      rw [he]
      exact h.2.1.2 _ hD
  obtain ⟨hu,hv'⟩ := h.2.2 U (filter_subset _ _) V (filter_subset _ _) hv hr
  exact ⟨w d₀,fun x hx => (mem_filter.mp (show x ∈ U from hu.symm ▸ hx)).2,
    fun d hd => (mem_filter.mp (show d ∈ V from hv'.symm ▸ hd)).2⟩

variable {p q : ℕ}

private lemma normalize (hp : 0 < p) (h : Cycle (edge p q) X D) :
    ∃ U V, U.card = X.card ∧ Cycle (edge (p / p.gcd q) (q / p.gcd q)) U V := by
  let a := p.gcd q
  have ha : 0 < a := Nat.gcd_pos_of_pos_left q hp
  have hpa : a ∣ p := Nat.gcd_dvd_left _ _
  have hqa : a ∣ q := Nat.gcd_dvd_right _ _
  have mod_eq (x d : ℕ) (he : edge p q x d) : x % a = d % a := by
    rcases he with rfl | rfl | rfl
    · rfl
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hpa, Nat.add_zero, Nat.mod_mod]
    · rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hqa, Nat.add_zero, Nat.mod_mod]
  obtain ⟨r,hx,hd⟩ := invariant h (· % a) mod_eq
  have recov (z : ℕ) (hz : z % a = r) : r + a * (z / a) = z := by
    rw [← hz, Nat.mod_add_div]
  have inj (W : Finset ℕ) (hw : ∀ z ∈ W, z % a = r) : Set.InjOn (· / a) ↑W := by
    intro x hxx y hyy e
    change x / a = y / a at e
    exact (recov x (hw x hxx)).symm.trans (by rw [e,recov y (hw y hyy)])
  refine ⟨_,_,card_image_iff.mpr (inj X hx),map_cycle h (inj X hx) (inj D hd) ?_⟩
  intro x hxx d hdd
  have aux (k : ℕ) (hk : a ∣ k) : x = d + k ↔ x/a = d/a + k/a := by
    rw [← Nat.mul_right_inj (b := x/a) ha.ne', Nat.mul_add, Nat.mul_div_cancel' hk]
    have := recov x (hx _ hxx)
    have := recov d (hd _ hdd)
    omega
  have hz := aux 0 (Nat.dvd_zero a)
  simp only [Nat.add_zero, Nat.zero_div] at hz
  exact or_congr hz (or_congr (aux p hpa) (aux q hqa))

private lemma middle (hp : 0 < p) (hpq : p < q) :
    0 < p / p.gcd q ∧ p / p.gcd q < q / p.gcd q := by
  refine ⟨Nat.div_gcd_pos_of_pos_left q hp, ?_⟩
  rw [← Nat.mul_lt_mul_left (Nat.gcd_pos_of_pos_left q hp),
    Nat.mul_div_cancel' (Nat.gcd_dvd_left p q), Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)]
  exact hpq

/-- Reflection about a common upper bound, with a three-unit shift on the left. -/
private lemma reflected (h : Cycle (edge 2 3) X D) : X.card ≤ 4 := by
  obtain ⟨d,hd⟩ := h.1
  obtain ⟨m,_,hm⟩ := (X ∪ D).exists_max_image id ⟨d,mem_union_right _ hd⟩
  have hx (x : ℕ) (hxx : x ∈ X) : x ≤ m := hm x (mem_union_left _ hxx)
  have hy (y : ℕ) (hyy : y ∈ D) : y ≤ m := hm y (mem_union_right _ hyy)
  let F := fun x => m - x + 3
  let G := fun y => m - y
  have hf : Set.InjOn F ↑X := by
    intro x hxx y hyy he
    have h1 := hx x hxx
    have h2 := hx y hyy
    unfold F at he
    omega
  have hg : Set.InjOn G ↑D := by
    intro x hxx y hyy he
    have h1 := hy x hxx
    have h2 := hy y hyy
    unfold G at he
    omega
  have he (x : ℕ) (hxx : x ∈ X) (y : ℕ) (hyy : y ∈ D) :
      edge 2 3 x y ↔ SmallMoves.edge 3 (F x) (G y) := by
    have h1 := hx x hxx
    have h2 := hy y hyy
    unfold edge SmallMoves.edge F G
    omega
  rw [← card_image_iff.mpr hf]
  exact SmallMoves.bound_three (map_cycle h hf hg he)

theorem bound_two (hp : 0 < p) (hpq : p < q) (hs : q / p.gcd q = 2)
    (h : Cycle (edge p q) X D) : X.card ≤ 2 := by
  obtain ⟨U,V,hc,hu⟩ := normalize hp h
  have := middle hp hpq
  rw [hs, show p / p.gcd q = 1 by omega] at hu
  rw [← hc]
  exact SmallMoves.bound_two hu

theorem bound_three (hp : 0 < p) (hpq : p < q) (hs : q / p.gcd q = 3)
    (h : Cycle (edge p q) X D) : X.card ≤ 4 := by
  obtain ⟨U,V,hc,hu⟩ := normalize hp h
  have := middle hp hpq
  rw [hs] at hu
  rw [← hc]
  rcases (show p / p.gcd q = 1 ∨ p / p.gcd q = 2 by omega) with he | he
  · rw [he] at hu
    exact SmallMoves.bound_three hu
  · rw [he] at hu
    exact reflected hu

/-- Any two matchings at normalized span two are connected by two-row moves. -/
theorem normalized_reachable_two (hp : 0 < p) (hpq : p < q) (hs : q / p.gcd q = 2)
    (hf : Legal (edge p q) X D f) (hg : Legal (edge p q) X D g) :
    Relation.ReflTransGen (Step (edge p q) X D 2) f g :=
  reachable (fun _ _ _ _ => bound_two hp hpq hs) hf hg

/-- Any two matchings at normalized span three are connected by four-row moves. -/
theorem normalized_reachable_three (hp : 0 < p) (hpq : p < q) (hs : q / p.gcd q = 3)
    (hf : Legal (edge p q) X D f) (hg : Legal (edge p q) X D g) :
    Relation.ReflTransGen (Step (edge p q) X D 4) f g :=
  reachable (fun _ _ _ _ => bound_three hp hpq hs) hf hg

#print axioms bound_two
#print axioms bound_three
#print axioms normalized_reachable_two
#print axioms normalized_reachable_three

end Normalized
