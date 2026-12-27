module

public import Menu

/-!
# Seven rows suffice for the high-leaf menu 0, 1, 3, 5

Subtract the least column. Starting with that column, grow the two ends
of the induced path in turn. The search checks only the four candidate
offsets at the currently exposed endpoint. The saturation argument below
ensures that it cannot skip a larger cycle, even for unbounded labels.
-/

@[expose] public section

namespace Menu

open Finset MatchingBound

namespace Seven

private def rows (d : ℕ) : List ℕ := [d, d + 1, d + 3, d + 5]

private def cols (x : ℕ) : List ℕ :=
  [x] ++ (if 1 ≤ x then [x - 1] else []) ++
    (if 3 ≤ x then [x - 3] else []) ++ (if 5 ≤ x then [x - 5] else [])

private def degree (N : ℕ → List ℕ) (s : List ℕ) (x : ℕ) : ℕ :=
  ((N x).filter fun y => s.contains y).length

private def over (N : ℕ → List ℕ) (s t : List ℕ) : Bool :=
  s.any fun x => 2 < degree N t x

private def first (N : ℕ → List ℕ) (s t : List ℕ) : Option ℕ :=
  s.find? fun x => degree N t x < 2

private inductive Action
  | done
  | addRow (d : ℕ)
  | addCol (x : ℕ)

/-- When both sides have an exposed vertex, add columns twice, then rows
twice, so the search grows both ends instead of following a single ray.
This scheduling choice only affects efficiency. -/
private def action (n : ℕ) (s t : List ℕ) : Action :=
  match first cols s t, first rows t s with
  | none, none => .done
  | some x, none => .addCol x
  | none, some d => .addRow d
  | some x, some d => if n % 4 = 0 ∨ n % 4 = 3 then .addCol x else .addRow d

/-- Running out of fuel is failure. Any branch with three visited
neighbors is impossible. A saturated branch must pass the size check. -/
private def verify : ℕ → List ℕ → List ℕ → Bool
  | 0, _, _ => false
  | n + 1, s, t =>
    if over cols s t || over rows t s then true
    else match action (s.length + t.length) s t with
    | .done => decide (s.length ≤ 7)
    | .addRow d => (rows d).all fun x => s.contains x || verify n (x :: s) t
    | .addCol x => (cols x).all fun d => t.contains d || verify n s (d :: t)

/-- The fifteenth vertex would force an overload on some visited vertex. -/
private theorem result : verify 15 [] [0] = true := by decide +kernel

private def lift (m : ℕ) (s : List ℕ) := s.toFinset.image (m + ·)

/-- One side of the given cycle. The candidate list must contain all possible
neighbors at or above the origin, without repetitions. -/
private structure Side (m : ℕ) (A B : Finset ℕ) (R : ℕ → ℕ → Prop)
    (N : ℕ → List ℕ) : Prop where
  nodup : ∀ x, (N x).Nodup
  mem : ∀ x y, y ∈ N x ↔ R (m + x) (m + y)
  lower : ∀ y ∈ B, m ≤ y
  reg : ∀ x ∈ A, ExactlyTwo (fun y => y ∈ B ∧ R x y)

variable {m : ℕ} {A B : Finset ℕ} {R : ℕ → ℕ → Prop} {N : ℕ → List ℕ}
  {s t : List ℕ} {x : ℕ}

private lemma mem_lift : x ∈ lift m s ↔ ∃ a ∈ s, m + a = x := by
  simp [lift]

private lemma extend {y : ℕ} (hs : lift m s ⊆ A) (hy : m + y ∈ A) :
    lift m (y :: s) ⊆ A := by
  intro z hz
  obtain ⟨a, ha, rfl⟩ := mem_lift.mp hz
  rcases List.mem_cons.mp ha with rfl | h
  · exact hy
  · exact hs (mem_lift.mpr ⟨a, h, rfl⟩)

/-- Count only the neighbors already visited. A count below two guarantees
a fresh neighbor in the actual cycle. At two the neighborhood is complete. -/
private lemma Side.count (h : Side m A B R N) (ha : m + x ∈ A) (ht : lift m t ⊆ B) :
    degree N t x ≤ 2 ∧
    (degree N t x < 2 → ∃ y ∈ N x, y ∉ t ∧ m + y ∈ B) ∧
    (2 ≤ degree N t x → ExactlyTwo (fun z => z ∈ lift m t ∧ R (m + x) z)) := by
  let S := lift m ((N x).filter fun y => t.contains y)
  have cardS : S.card = degree N t x := by
    exact (card_image_of_injective _ (fun _ _ e => Nat.add_left_cancel e)).trans
      (List.toFinset_card_of_nodup ((h.nodup x).filter _))
  have inS (z : ℕ) : z ∈ S ↔ z ∈ lift m t ∧ R (m + x) z := by
    simp only [S, mem_lift, List.mem_filter, List.contains_iff_mem, h.mem]
    constructor
    · rintro ⟨y, ⟨hr, hy⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, hr⟩
    · rintro ⟨⟨y, hy, rfl⟩, hr⟩
      exact ⟨y, ⟨hr, hy⟩, rfl⟩
  obtain ⟨a, b, hab, he⟩ := h.reg _ ha
  have sub : S ⊆ {a, b} := by
    intro z hz
    obtain ⟨hm, hr⟩ := (inS z).mp hz
    simpa only [mem_insert, mem_singleton] using (he z).mp ⟨ht hm, hr⟩
  have cardP : ({a, b} : Finset ℕ).card = 2 := card_pair hab
  rw [← cardS]
  refine ⟨(card_le_card sub).trans_eq cardP, ?_, ?_⟩
  · intro hl
    by_contra hn
    have rev : ({a, b} : Finset ℕ) ⊆ S := by
      intro z hz
      obtain ⟨hB, hr⟩ := (he z).mpr (by simpa only [mem_insert, mem_singleton] using hz)
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le (h.lower z hB)
      apply (inS _).mpr
      refine ⟨mem_lift.mpr ⟨y, ?_, rfl⟩, hr⟩
      by_contra hy
      exact hn ⟨y, (h.mem x y).mpr hr, hy, hB⟩
    exact hl.not_ge (cardP ▸ card_le_card rev)
  · intro hl
    have eq := eq_of_subset_of_card_le sub (cardP.trans_le hl)
    refine ⟨a, b, hab, fun z => ?_⟩
    simp only [← inS z, eq, mem_insert, mem_singleton]

private lemma Side.not_over (h : Side m A B R N)
    (hs : lift m s ⊆ A) (ht : lift m t ⊆ B) : over N s t = false := by
  by_contra! ho
  have ho' := Bool.eq_true_of_not_eq_false ho
  unfold over at ho'
  obtain ⟨x, hx, hl⟩ := List.any_eq_true.mp ho'
  exact (h.count (hs (mem_lift.mpr ⟨x, hx, rfl⟩)) ht).1.not_gt (of_decide_eq_true hl)

private lemma Side.fresh (h : Side m A B R N) (hs : lift m s ⊆ A) (ht : lift m t ⊆ B)
    (he : first N s t = some x) : ∃ y ∈ N x, y ∉ t ∧ m + y ∈ B := by
  have hx := hs (mem_lift.mpr ⟨x, List.mem_of_find?_eq_some he, rfl⟩)
  unfold first at he
  have hh := List.find?_some he
  exact (h.count hx ht).2.1 (of_decide_eq_true hh)

private lemma Side.full (h : Side m A B R N) (hs : lift m s ⊆ A) (ht : lift m t ⊆ B)
    (he : first N s t = none) :
    ∀ z ∈ lift m s, ExactlyTwo (fun w => w ∈ lift m t ∧ R z w) := by
  intro z hz
  obtain ⟨x, hx, rfl⟩ := mem_lift.mp hz
  apply (h.count (hs hz) ht).2.2
  exact Nat.le_of_not_lt (fun hl => (List.find?_eq_none.mp he x hx) (decide_eq_true hl))

/-- At every step, either all visited vertices are saturated or the chosen
endpoint has an unvisited neighbor in the actual cycle. -/
private lemma action_sound (n : ℕ) (hx : Side m A B R cols)
    (hd : Side m B A (fun y z => R z y) rows)
    (hs : lift m s ⊆ A) (ht : lift m t ⊆ B) :
    match action n s t with
    | .done => Regular R (lift m s) (lift m t)
    | .addRow d => ∃ y ∈ rows d, y ∉ s ∧ m + y ∈ A
    | .addCol x => ∃ y ∈ cols x, y ∉ t ∧ m + y ∈ B := by
  unfold action
  cases h₁ : first cols s t with
  | none =>
    cases h₂ : first rows t s with
    | none => exact ⟨hx.full hs ht h₁, hd.full ht hs h₂⟩
    | some d => exact hd.fresh ht hs h₂
  | some x =>
    cases h₂ : first rows t s with
    | none => exact hx.fresh hs ht h₁
    | some d =>
      by_cases hh : n % 4 = 0 ∨ n % 4 = 3
      · simpa only [ite_eq_left hh] using hx.fresh hs ht h₁
      · simpa only [ite_eq_right hh] using hd.fresh ht hs h₂

/-- A successful search certifies the bound uniformly in the translation m. -/
private lemma sound (hc : Cycle R A B) (hx : Side m A B R cols)
    (hd : Side m B A (fun y z => R z y) rows)
    (n : ℕ) (hs : lift m s ⊆ A) (ht : lift m t ⊆ B)
    (hne : 0 ∈ t) (hv : verify n s t = true) : A.card ≤ 7 := by
  induction n generalizing s t with
  | zero => simp [verify] at hv
  | succ n ih =>
    have h := action_sound (s.length + t.length) hx hd hs ht
    rw [verify, hx.not_over hs ht, hd.not_over ht hs] at hv
    cases he : action (s.length + t.length) s t with
    | done =>
      simp only [he] at h
      have hle : s.length ≤ 7 := by simpa [he] using hv
      have hn : (lift m t).Nonempty := ⟨m+0, mem_lift.mpr ⟨0, hne, rfl⟩⟩
      have eq := (hc.2.2 _ hs _ ht hn h).1
      rw [← eq]
      exact card_image_le.trans ((List.toFinset_card_le _).trans hle)
    | addRow d =>
      simp only [he] at h
      obtain ⟨y, hy, hn, ha⟩ := h
      have hy' : ∀ x ∈ rows d, x ∈ s ∨ verify n (x :: s) t = true := by
        simpa [he, List.all_eq_true] using hv
      exact ih (extend hs ha) ht hne ((hy' y hy).resolve_left hn)
    | addCol x =>
      simp only [he] at h
      obtain ⟨y, hy, hn, hb⟩ := h
      have hy' : ∀ d ∈ cols x, d ∈ t ∨ verify n s (d :: t) = true := by
        simpa [he, List.all_eq_true] using hv
      exact ih hs (extend ht hb) (List.mem_cons_of_mem _ hne) ((hy' y hy).resolve_left hn)

private lemma relation (x d : ℕ) :
    offset {0, 1, 3, 5} x d ↔ x = d ∨ x = d + 1 ∨ x = d + 3 ∨ x = d + 5 := by
  simp [offset]

private lemma cols_side (hc : Cycle (offset {0,1,3,5}) A B) (hm : ∀ d ∈ B, m ≤ d) :
    Side m A B (offset {0,1,3,5}) cols := by
  refine ⟨?_, ?_, hm, hc.2.1.1⟩
  · intro x
    unfold cols
    split_ifs <;> simp <;> omega
  · intro x d
    rw [relation]
    unfold cols
    split_ifs <;> simp <;> omega

private lemma rows_side (hc : Cycle (offset {0,1,3,5}) A B) (hm : ∀ d ∈ B, m ≤ d) :
    Side m B A (fun y z => offset {0,1,3,5} z y) rows := by
  refine ⟨?_, ?_, ?_, hc.2.1.2⟩
  · intro d
    simp [rows]
  · intro d x
    simp [rows, relation]
    omega
  · intro x hx
    obtain ⟨a, b, _, he⟩ := hc.2.1.1 x hx
    obtain ⟨ha, c, _, h⟩ := (he a).mpr (.inl rfl)
    have := hm a ha
    omega

end Seven

/-- Every chordless cycle for offsets 0, 1, 3, 5 uses at most seven rows. -/
theorem seven_bound : Bound (offset {0,1,3,5}) (fun _ => True) 7 := by
  intro X D _ hc
  let m := D.min' hc.1
  have hm : ∀ d ∈ D, m ≤ d := fun d hd => D.min'_le d hd
  exact Seven.sound hc (Seven.cols_side hc hm) (Seven.rows_side hc hm) 15
    (by simp [Seven.lift]) (by simpa [Seven.lift] using D.min'_mem hc.1)
    (by simp) Seven.result

#print axioms seven_bound

end Menu
