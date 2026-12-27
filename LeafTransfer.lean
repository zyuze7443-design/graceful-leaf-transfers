module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# 在两个固定顶点之间转移叶子

背景 https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/Wikipedia/GracefulLabeling.lean

只研究顶点标号固定、部分叶子在两个父节点间改接的操作。
S 是可动叶子的标号集。其余边不动，所以比较边差多重集时可以消去它们。
不要求叶子处在两个父节点之间，也不要求标号连续。
-/

@[expose] public section

namespace LeafTransfer

/-- 整数轴上以 p 为中心，绝对距离为 d 的点的权重和。 -/
def countAt (S : Finset ℤ) (w : ℤ → ℤ) (p : ℤ) (d : ℕ) : ℤ :=
  ∑ x ∈ S, if (x - p).natAbs = d then w x else 0

private lemma point_sum {S : Finset ℤ} {w : ℤ → ℤ} (hw : ∀ x ∉ S, w x = 0) (y : ℤ) :
    (∑ x ∈ S, if x = y then w x else 0) = w y := by
  by_cases hy : y ∈ S
  · rw [Finset.sum_eq_single_of_mem y hy (fun x _ h => ite_eq_right h), ite_eq_left rfl]
  · rw [hw y hy]
    exact Finset.sum_eq_zero fun x hx => ite_eq_right (by rintro rfl; contradiction)

/-- 距离零只计一次，其他距离有左右两个位置。 -/
private lemma two_sides {S : Finset ℤ} {w : ℤ → ℤ} (hw : ∀ x ∉ S, w x = 0)
    (p u : ℤ) :
    w (p + u) + w (p - u) =
      countAt S w p u.natAbs + (if u = 0 then countAt S w p u.natAbs else 0) := by
  rw [← point_sum hw (p + u), ← point_sum hw (p - u)]
  unfold countAt
  by_cases hu : u = 0
  · rw [ite_eq_left hu, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Int.natAbs_eq_natAbs_iff]
    split_ifs <;> omega
  · rw [ite_eq_right hu, add_zero, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Int.natAbs_eq_natAbs_iff]
    split_ifs <;> omega

/-- 若两个中心的每个距离层都有相同的总权重，则反对称部分有非零周期。
它又仅有有限个非零值点，所以它处处为零。 -/
private lemma reflection_of_balance {S : Finset ℤ} {w : ℤ → ℤ}
    (hw : ∀ x ∉ S, w x = 0) {a b : ℤ} (hab : a ≠ b)
    (h : ∀ u : ℤ, w (a + u) + w (a - u) = w (b + u) + w (b - u)) :
    ∀ x, w x = w (a + b - x) := by
  let bad := (S ∪ S.image (fun x => a + b - x)).filter (fun x => w x ≠ w (a + b - x))
  have mem_bad (x : ℤ) (hx : w x ≠ w (a + b - x)) : x ∈ bad := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union.mpr ?_, hx⟩
    by_cases hx' : x ∈ S
    · exact Or.inl hx'
    · right
      refine Finset.mem_image.mpr ⟨a + b - x, ?_, by omega⟩
      by_contra h'
      exact hx ((hw x hx').trans (hw _ h').symm)
  intro z
  by_contra hz
  obtain ⟨x, hx, hmax⟩ := bad.exists_max_image id ⟨z, mem_bad z hz⟩
  have hx' := (Finset.mem_filter.mp hx).2
  have above (y : ℤ) (hy : x < y) : w y = w (a + b - y) := by
    by_contra he
    exact (not_le.mpr hy) (hmax y (mem_bad y he))
  rcases lt_or_gt_of_ne hab with hab' | hab'
  · have he := h (x - a)
    rw [show a + (x - a) = x by omega, show b - (x - a) = a + b - x by omega,
        above (b + (x - a)) (by omega),
        show a + b - (b + (x - a)) = a - (x - a) by omega] at he
    omega
  · have he := h (x - b)
    rw [show b + (x - b) = x by omega, show a - (x - b) = a + b - x by omega,
        above (a + (x - b)) (by omega),
        show a + b - (a + (x - b)) = b - (x - b) by omega] at he
    omega

/-- 有限支撑整数权重的两中心反射判据。 -/
theorem weighted_iff {S : Finset ℤ} {w : ℤ → ℤ} (hw : ∀ x ∉ S, w x = 0)
    {a b : ℤ} (hab : a ≠ b) :
    (∀ d, countAt S w a d = countAt S w b d) ↔ ∀ x, w x = w (a + b - x) := by
  constructor
  · intro h
    apply reflection_of_balance hw hab
    intro u
    rw [two_sides hw a u, two_sides hw b u, h]
  · intro h d
    have he : w (a + d) + w (a - d) = w (b + d) + w (b - d) := by
      rw [h (a + d), h (a - d), show a + b - (a + d) = b - d by omega,
          show a + b - (a - d) = b + d by omega, add_comm]
    rw [two_sides hw a d, two_sides hw b d] at he
    simp only [Int.natAbs_natCast] at he
    split_ifs at he <;> omega

/-- true 表示挂在 a，false 表示挂在 b。 -/
def edgeLength (a b : ℤ) (f : ℤ → Bool) (x : ℤ) : ℕ :=
  (x - if f x then a else b).natAbs

/-- 可动叶子的边差直方图，记录重数。 -/
def histogram (S : Finset ℤ) (a b : ℤ) (f : ℤ → Bool) (d : ℕ) : ℤ :=
  ∑ x ∈ S, if edgeLength a b f x = d then 1 else 0

/-- 从 a 到 b 记 +1，反向记 -1，未改接或不是可动叶子的标号记 0。 -/
def flux (S : Finset ℤ) (f g : ℤ → Bool) (x : ℤ) : ℤ :=
  if x ∈ S then (if f x then 1 else 0) - (if g x then 1 else 0) else 0

private lemma balance (S : Finset ℤ) (a b : ℤ) (f g : ℤ → Bool) (d : ℕ) :
    histogram S a b f d - histogram S a b g d =
      countAt S (flux S f g) a d - countAt S (flux S f g) b d := by
  unfold histogram countAt
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  cases hf : f x <;> cases hg : g x <;>
    simp [flux, edgeLength, hx, hf, hg]
  split_ifs <;> omega

/-- 主判据。固定标号下，双向、任意批量的改接保持边差多重集，
当且仅当两个方向的改接分别关于 (a+b)/2 对称。 -/
theorem transfer_iff (S : Finset ℤ) {a b : ℤ} (hab : a ≠ b) (f g : ℤ → Bool) :
    (∀ d, histogram S a b f d = histogram S a b g d) ↔
    ∀ x, flux S f g x = flux S f g (a + b - x) := by
  have h0 : ∀ x ∉ S, flux S f g x = 0 := fun x hx => by simp [flux, hx]
  rw [← weighted_iff h0 hab]
  exact forall_congr' fun d => by rw [← sub_eq_zero, balance, sub_eq_zero]

/-- 固定其余边的边差重数 core，要求 1 到 m 各出现一次，其余均为零。
这里单独表达优美标号的边差条件。点标号与核心边均不改变。 -/
def Full (core : ℕ → ℤ) (m : ℕ) (S : Finset ℤ) (a b : ℤ) (f : ℤ → Bool) : Prop :=
  ∀ d, core d + histogram S a b f d = if 1 ≤ d ∧ d ≤ m then 1 else 0

theorem full_iff {core : ℕ → ℤ} {m : ℕ} {S : Finset ℤ} {a b : ℤ}
    (hab : a ≠ b) {f : ℤ → Bool} (hf : Full core m S a b f) (g : ℤ → Bool) :
    Full core m S a b g ↔ ∀ x, flux S f g x = flux S f g (a + b - x) := by
  rw [← transfer_iff S hab f g]
  constructor
  · exact fun hg d => add_left_cancel ((hf d).trans (hg d).symm)
  · exact fun he d => by rw [← he d, hf d]

/-- 只让 T 中的叶子改接。 -/
def toggle (f : ℤ → Bool) (T : Finset ℤ) (x : ℤ) : Bool :=
  if x ∈ T then !(f x) else f x

private lemma flux_toggle {S T : Finset ℤ} (hT : T ⊆ S) (f : ℤ → Bool) (x : ℤ) :
    flux S f (toggle f T) x = if x ∈ T then (if f x then 1 else -1) else 0 := by
  by_cases hx : x ∈ T
  · cases hf : f x <;> simp [flux, toggle, hx, hT hx, hf]
  · simp [flux, toggle, hx]

/-- 判据的集合形式。每个改接的叶子都要有同方向改接的镜像，镜像可以是自己。 -/
theorem toggle_iff {S T : Finset ℤ} (hT : T ⊆ S) {a b : ℤ} (hab : a ≠ b)
    (f : ℤ → Bool) :
    (∀ d, histogram S a b f d = histogram S a b (toggle f T) d) ↔
    ∀ x ∈ T, a + b - x ∈ T ∧ f x = f (a + b - x) := by
  rw [transfer_iff S hab f]
  simp only [flux_toggle hT]
  constructor
  · intro h x hx
    have he := h x
    by_cases hy : a + b - x ∈ T <;>
      cases hp : f x <;> cases hq : f (a + b - x) <;> simp_all
  · intro h x
    by_cases hx : x ∈ T
    · obtain ⟨hy, he⟩ := h x hx
      simp [hx, hy, he]
    · have hy : a + b - x ∉ T := by
        intro hy
        exact hx (by simpa using (h _ hy).1)
      simp [hx, hy]

/-- 每个可独立转移的对称对取较小的标号为代表，中点若存在就取自身。 -/
def reps (S : Finset ℤ) (t : ℤ) (f : ℤ → Bool) : Finset ℤ :=
  S.filter (fun x => x ≤ t - x ∧ t - x ∈ S ∧ f x = f (t - x))

/-- 所有保持边差多重集的改接集合，包含空集。 -/
noncomputable def valid (S : Finset ℤ) (a b : ℤ) (f : ℤ → Bool) : Finset (Finset ℤ) := by
  classical
  exact S.powerset.filter fun T =>
    ∀ d, histogram S a b f d = histogram S a b (toggle f T) d

private lemma mem_valid {S T : Finset ℤ} {a b : ℤ} (hab : a ≠ b) (f : ℤ → Bool) :
    T ∈ valid S a b f ↔ T ⊆ S ∧ ∀ x ∈ T, a + b - x ∈ T ∧ f x = f (a + b - x) := by
  classical
  simp only [valid, Finset.mem_filter, Finset.mem_powerset]
  exact and_congr_right fun h => toggle_iff h hab f

private def expand (t : ℤ) (U : Finset ℤ) : Finset ℤ :=
  U ∪ U.image (fun x => t - x)

private lemma mem_expand {t x : ℤ} {U : Finset ℤ} :
    x ∈ expand t U ↔ x ∈ U ∨ t - x ∈ U := by
  simp only [expand, Finset.mem_union, Finset.mem_image]
  apply or_congr_right
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [show t - x = y by omega]
  · exact fun hy => ⟨t - x, hy, by omega⟩

/-- 计数定理。固定两父节点、标号及其余边，所有保边差的改接方案恰为 2^k 种。 -/
theorem card_valid (S : Finset ℤ) {a b : ℤ} (hab : a ≠ b) (f : ℤ → Bool) :
    (valid S a b f).card = 2 ^ (reps S (a + b) f).card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij' (fun T _ => T.filter (fun x => x ≤ a + b - x))
    (fun U _ => expand (a + b) U) ?_ ?_ ?_ ?_
  · intro T hT
    obtain ⟨hsub, hsym⟩ := (mem_valid hab f).mp hT
    refine Finset.mem_powerset.mpr ?_
    intro x hx
    obtain ⟨hx, hle⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hsub hx, hle, hsub (hsym _ hx).1, (hsym _ hx).2⟩
  · intro U hU
    have spec (x : ℤ) (hx : x ∈ U) := Finset.mem_filter.mp (Finset.mem_powerset.mp hU hx)
    refine (mem_valid hab f).mpr ⟨?_, ?_⟩
    · intro x hx
      rcases mem_expand.mp hx with hu | hu
      · exact (spec _ hu).1
      · simpa using (spec _ hu).2.2.1
    · intro x hx
      rw [mem_expand] at hx ⊢
      simp only [sub_sub_cancel]
      refine ⟨hx.symm, ?_⟩
      rcases hx with hu | hu
      · exact (spec _ hu).2.2.2
      · simpa using (spec _ hu).2.2.2.symm
  · intro T hT
    have hsym := ((mem_valid hab f).mp hT).2
    ext x
    simp only [mem_expand, Finset.mem_filter, sub_sub_cancel]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · simpa using (hsym _ hx).1
    · intro hx
      rcases le_total x (a + b - x) with h | h
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨(hsym _ hx).1, h⟩
  · intro U hU
    have small (x : ℤ) (hx : x ∈ U) := (Finset.mem_filter.mp (Finset.mem_powerset.mp hU hx)).2.1
    ext x
    simp only [Finset.mem_filter, mem_expand]
    constructor
    · rintro ⟨hu | hu, hle⟩
      · exact hu
      · have := small _ hu
        rwa [show x = a + b - x by omega]
    · exact fun hu => ⟨Or.inl hu, small _ hu⟩

#print axioms weighted_iff
#print axioms transfer_iff
#print axioms full_iff
#print axioms toggle_iff
#print axioms card_valid

end LeafTransfer
