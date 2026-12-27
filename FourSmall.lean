module

public import Menu

/-!
# Short cycles for the four offsets 0, 1, 2, 4

Start at the largest row t and follow the two branches of a cycle.
If they do not close a square or a hexagon, the row labels have to be
t, t-1, t-2 and t-5. The two branches then close an eight-cycle.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound

private abbrev smallEdge := offset {0,1,2,4}

private lemma small_iff (x d : ℕ) :
    smallEdge x d ↔ x = d ∨ x = d+1 ∨ x = d+2 ∨ x = d+4 := by
  simp only [smallEdge, offset, mem_insert, mem_singleton, or_and_right,
    exists_or, exists_eq_left, Nat.add_zero]

private lemma next_vertex {P : ℕ → Prop} (h : ExactlyTwo P) (x : ℕ) :
    ∃ y, P y ∧ x ≠ y := by
  obtain ⟨a,b,hab,he⟩ := h
  by_cases hx : x = a
  · exact ⟨b,(he b).mpr (.inr rfl),hx.symm ▸ hab⟩
  · exact ⟨a,(he a).mpr (.inl rfl),hx⟩

private lemma exclude {P : ℕ → Prop} (h : ExactlyTwo P) {x y z : ℕ}
    (hx : P x) (hy : P y) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : ¬P z := by
  obtain ⟨a,b,_,he⟩ := h
  intro hz
  have := (he _).mp hx
  have := (he _).mp hy
  have := (he _).mp hz
  omega

private lemma keep_pair {P : ℕ → Prop} {S U : Finset ℕ}
    (h : ExactlyTwo (fun z => z ∈ S ∧ P z)) (hs : U ⊆ S)
    {a b : ℕ} (hab : a ≠ b) (ha : a ∈ U) (hb : b ∈ U) (hpa : P a) (hpb : P b) :
    ExactlyTwo (fun z => z ∈ U ∧ P z) := by
  refine ⟨a,b,hab,fun z => ⟨?_,?_⟩⟩
  · rintro ⟨hz,hpz⟩
    by_contra he
    exact exclude h ⟨hs ha,hpa⟩ ⟨hs hb,hpb⟩ hab (Ne.symm (not_or.mp he).1)
      (Ne.symm (not_or.mp he).2) ⟨hs hz,hpz⟩
  · rintro (rfl | rfl)
    · exact ⟨ha,hpa⟩
    · exact ⟨hb,hpb⟩

variable {t d e y z u w v : ℕ} {X D : Finset ℕ}

/-- The larger column d leads to row t-1 unless the branches close a square. -/
private lemma first_branch (hty : y < t) (htz : z < t) (hed : e < d)
    (hte : smallEdge t e) (hyd : smallEdge y d)
    (hze : smallEdge z e) (hye : ¬smallEdge y e) (hzd : ¬smallEdge z d) :
    y+1 = t ∧ e+4 = t ∧ (z+2 = t ∨ z+3 = t ∨ z+4 = t) := by
  simp only [small_iff] at *
  omega

/-- The next column u on the first branch must be t-5, and has no way
to continue except through its own row w. -/
private lemma second_branch (hy : y+1 = t) (he : e+4 = t)
    (hz : z+2 = t ∨ z+3 = t ∨ z+4 = t) (hw : w < t) (hyw : y ≠ w)
    (hwe : ¬smallEdge w e) (hyu : smallEdge y u) (htu : ¬smallEdge t u)
    (hzu : ¬smallEdge z u) (hwu : smallEdge w u) :
    z+2 = t ∧ w+5 = t := by
  simp only [small_iff] at *
  omega

private lemma last_edge (hy : y+1 = t) (he : e+4 = t)
    (hz : z+2 = t) (hw : w+5 = t) (hzv : smallEdge z v)
    (htv : ¬smallEdge t v) (hyv : ¬smallEdge y v) : smallEdge w v := by
  simp only [small_iff] at *
  omega

private lemma close_walk {Y E : Finset ℕ} (hc : Cycle smallEdge X D)
    (hs : Y ⊆ X) (ht : E ⊆ D) (hne : E.Nonempty) (hcard : Y.card ≤ 4)
    (hr : ∀ x ∈ Y, ∃ a b, a ≠ b ∧ a ∈ E ∧ b ∈ E ∧ smallEdge x a ∧ smallEdge x b)
    (hd : ∀ a ∈ E, ∃ x y, x ≠ y ∧ x ∈ Y ∧ y ∈ Y ∧ smallEdge x a ∧ smallEdge y a) :
    X.card ≤ 4 := by
  have hreg : Regular smallEdge Y E := by
    constructor
    · intro x hx
      obtain ⟨a,b,hab,ha,hb,hxa,hxb⟩ := hr x hx
      exact keep_pair (hc.2.1.1 x (hs hx)) ht hab ha hb hxa hxb
    · intro a ha
      obtain ⟨x,y,hxy,hx,hy,hxa,hya⟩ := hd a ha
      exact keep_pair (hc.2.1.2 a (ht ha)) hs hxy hx hy hxa hya
  rwa [← (hc.2.2 Y hs E ht hne hreg).1]

private lemma walk (hc : Cycle smallEdge X D) (ht : t ∈ X) (hm : ∀ x ∈ X, x ≤ t)
    (hd : d ∈ D) (he : e ∈ D) (hed : e < d) (htd : smallEdge t d) (hte : smallEdge t e) :
    X.card ≤ 4 := by
  have hde := hed.ne'
  obtain ⟨y,⟨hy,hyd⟩,hty⟩ := next_vertex (hc.2.1.2 d hd) t
  obtain ⟨z,⟨hz,hze⟩,htz⟩ := next_vertex (hc.2.1.2 e he) t
  by_cases hyz : y = z
  · subst z
    refine close_walk (Y := {t,y}) (E := {d,e}) hc (by simp [insert_subset_iff,ht,hy])
      (by simp [insert_subset_iff,hd,he]) (by simp) (by simp [hty]) ?_ ?_
    · simp only [forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨⟨d,e,hde,by simp,by simp,htd,hte⟩,⟨d,e,hde,by simp,by simp,hyd,hze⟩⟩
    · simp only [forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨⟨t,y,hty,by simp,by simp,htd,hyd⟩,⟨t,y,hty,by simp,by simp,hte,hze⟩⟩
  have hye : ¬smallEdge y e := fun h =>
    exclude (hc.2.1.2 e he) ⟨ht,hte⟩ ⟨hz,hze⟩ htz hty (Ne.symm hyz) ⟨hy,h⟩
  have hzd : ¬smallEdge z d := fun h =>
    exclude (hc.2.1.2 d hd) ⟨ht,htd⟩ ⟨hy,hyd⟩ hty htz hyz ⟨hz,h⟩
  obtain ⟨ey,ee,ez⟩ := first_branch ((hm y hy).lt_of_ne hty.symm)
    ((hm z hz).lt_of_ne htz.symm) hed hte hyd hze hye hzd
  obtain ⟨u,⟨hu,hyu⟩,hdu⟩ := next_vertex (hc.2.1.1 y hy) d
  have heu : e ≠ u := fun h => hye (h.symm ▸ hyu)
  have htu : ¬smallEdge t u := fun h =>
    exclude (hc.2.1.1 t ht) ⟨hd,htd⟩ ⟨he,hte⟩ hde hdu heu ⟨hu,h⟩
  by_cases hzu : smallEdge z u
  · refine close_walk (Y := {t,y,z}) (E := {d,e,u}) hc (by simp [insert_subset_iff,ht,hy,hz])
      (by simp [insert_subset_iff,hd,he,hu]) (by simp) (by simp [hty,htz,hyz]) ?_ ?_
    · simp only [forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨⟨d,e,hde,by simp,by simp,htd,hte⟩,⟨d,u,hdu,by simp,by simp,hyd,hyu⟩,
        ⟨e,u,heu,by simp,by simp,hze,hzu⟩⟩
    · simp only [forall_mem_insert, mem_singleton, forall_eq]
      exact ⟨⟨t,y,hty,by simp,by simp,htd,hyd⟩,⟨t,z,htz,by simp,by simp,hte,hze⟩,
        ⟨y,z,hyz,by simp,by simp,hyu,hzu⟩⟩
  obtain ⟨w,⟨hw,hwu⟩,hyw⟩ := next_vertex (hc.2.1.2 u hu) y
  have htw : t ≠ w := fun h => htu (h.symm ▸ hwu)
  have hzw : z ≠ w := fun h => hzu (h.symm ▸ hwu)
  have hwe : ¬smallEdge w e := fun h =>
    exclude (hc.2.1.2 e he) ⟨ht,hte⟩ ⟨hz,hze⟩ htz htw hzw ⟨hw,h⟩
  obtain ⟨ez',ew⟩ := second_branch ey ee ez ((hm w hw).lt_of_ne htw.symm) hyw hwe hyu htu hzu hwu
  obtain ⟨v,⟨hv,hzv⟩,hev⟩ := next_vertex (hc.2.1.1 z hz) e
  have hdv : d ≠ v := fun h => hzd (h.symm ▸ hzv)
  have huv : u ≠ v := fun h => hzu (h.symm ▸ hzv)
  have htv : ¬smallEdge t v := fun h =>
    exclude (hc.2.1.1 t ht) ⟨hd,htd⟩ ⟨he,hte⟩ hde hdv hev ⟨hv,h⟩
  have hyv : ¬smallEdge y v := fun h =>
    exclude (hc.2.1.1 y hy) ⟨hd,hyd⟩ ⟨hu,hyu⟩ hdu hdv huv ⟨hv,h⟩
  have hwv := last_edge ey ee ez' ew hzv htv hyv
  refine close_walk (Y := {t,y,z,w}) (E := {d,e,u,v}) hc
    (by simp [insert_subset_iff,ht,hy,hz,hw]) (by simp [insert_subset_iff,hd,he,hu,hv])
    (by simp) (by simp [hty,htz,htw,hyz,hyw,hzw]) ?_ ?_
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨⟨d,e,hde,by simp,by simp,htd,hte⟩,⟨d,u,hdu,by simp,by simp,hyd,hyu⟩,
      ⟨e,v,hev,by simp,by simp,hze,hzv⟩,⟨u,v,huv,by simp,by simp,hwu,hwv⟩⟩
  · simp only [forall_mem_insert, mem_singleton, forall_eq]
    exact ⟨⟨t,y,hty,by simp,by simp,htd,hyd⟩,⟨t,z,htz,by simp,by simp,hte,hze⟩,
      ⟨y,w,hyw,by simp,by simp,hyu,hwu⟩,⟨z,w,hzw,by simp,by simp,hzv,hwv⟩⟩

/-- Every induced cycle for offsets 0, 1, 2, 4 uses at most four rows. -/
theorem small_bound : Bound (offset {0,1,2,4}) (fun _ => True) 4 := by
  intro X D _ hc
  obtain ⟨q,hq⟩ := hc.1
  obtain ⟨x,⟨hx,_⟩,_⟩ := next_vertex (hc.2.1.2 q hq) 0
  obtain ⟨t,ht,hm⟩ := X.exists_max_image id ⟨x,hx⟩
  obtain ⟨d,e,hde,H⟩ := hc.2.1.1 t ht
  obtain ⟨hd,htd⟩ := (H d).mpr (.inl rfl)
  obtain ⟨he,hte⟩ := (H e).mpr (.inr rfl)
  rcases lt_or_gt_of_ne hde with h | h
  · exact walk hc ht hm he hd h hte htd
  · exact walk hc ht hm hd he h htd hte

#print axioms small_bound

end Menu
