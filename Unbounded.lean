module

public import Mathlib.Data.Nat.Basic

/-!
# 三个候选父节点下，保持优美标号所需的同时改接数没有统一上界

取 k ≥ 2，顶点按 0,…,2k+1 标号。固定边 (0,2k+1)、(1,2k+1) 及 (1,x), 2 ≤ x ≤ k。
叶子 k+1,…,2k 分别在 0,1,k 中选一个父节点。以下逐条编码边差并证明分类。
顶点本身就是标号，各叶子比任一候选父节点大，故边差写作自然数减法。
-/

@[expose] public section

namespace UnboundedTransfer

/-- 叶子只能接在三个指定的标号上。区间外 p 的取值无关。 -/
def Allowed (k : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x, k < x → x ≤ 2*k → p x = 0 ∨ p x = 1 ∨ p x = k

/-- 两条通往 2k+1 的边、固定在 1 的叶子，以及可动叶子给出的全部边差。 -/
def Occurs (k : ℕ) (p : ℕ → ℕ) (d : ℕ) : Prop :=
  d = 2*k+1 ∨ d = 2*k ∨ (∃ x, 2 ≤ x ∧ x ≤ k ∧ x-1 = d) ∨
  ∃ x, k < x ∧ x ≤ 2*k ∧ x - p x = d

def Good (k : ℕ) (p : ℕ → ℕ) : Prop :=
  Allowed k p ∧ ∀ d, (1 ≤ d ∧ d ≤ 2*k+1) ↔ Occurs k p d

def First (k : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ x, k < x → x ≤ 2*k → p x = 1

def Second (k : ℕ) (p : ℕ → ℕ) : Prop :=
  p (2*k) = k ∧ ∀ x, k < x → x < 2*k → p x = 0

private lemma in_range {k d : ℕ} {p : ℕ → ℕ} (hk : 2 ≤ k) (ha : Allowed k p) (hd : Occurs k p d) :
    1 ≤ d ∧ d ≤ 2*k+1 := by
  rcases hd with h | h | ⟨x, hx, hx', h⟩ | ⟨x, hx, hx', h⟩
  · omega
  · omega
  · omega
  · have := ha x hx hx'
    omega

private lemma middle {k d : ℕ} {p : ℕ → ℕ} (hg : Good k p) (hl : k ≤ d) (hu : d < 2*k) :
    ∃ x, k < x ∧ x ≤ 2*k ∧ x - p x = d := by
  rcases (hg.2 d).mp (by omega) with h | h | ⟨x, hx, hx', h⟩ | h
  · omega
  · omega
  · omega
  · exact h

/-- 中间每个差 d > k 都只能来自 d 接 0 或 d+1 接 1。 -/
private lemma adjacent {k d : ℕ} {p : ℕ → ℕ} (hg : Good k p) (hl : k < d) (hu : d < 2*k) :
    p d = 0 ∨ p (d+1) = 1 := by
  obtain ⟨x, hx, hx', he⟩ := middle hg (by omega) hu
  rcases hg.1 x hx hx' with h | h | h
  · left
    rwa [show d = x by omega]
  · right
    rwa [show d+1 = x by omega]
  · omega

private lemma propagate {k : ℕ} {p : ℕ → ℕ} (hg : Good k p) {x : ℕ}
    (hx : k < x) (hp : p x = 1) :
    ∀ y, x ≤ y → y ≤ 2*k → p y = 1 := by
  intro y hxy
  induction y, hxy using Nat.le_induction with
  | base => exact fun _ => hp
  | succ y hy ih =>
    intro hu
    exact (adjacent hg (by omega : k < y) (by omega)).resolve_left (by
      have := ih (by omega)
      omega)

private lemma classify {k : ℕ} (hk : 2 ≤ k) {p : ℕ → ℕ} (hg : Good k p) :
    First k p ∨ Second k p := by
  by_cases h : p (k+1) = 1
  · left
    exact fun x hx hx' => propagate hg (by omega) h x hx hx'
  · right
    have last : p (2*k) = k := by
      obtain ⟨x, hx, hx', he⟩ := middle hg le_rfl (by omega)
      rcases hg.1 x hx hx' with hp | hp | hp
      · omega
      · exact (h (by rwa [show k+1 = x by omega])).elim
      · rwa [show 2*k = x by omega]
    refine ⟨last, ?_⟩
    intro x hx hx'
    apply (adjacent hg hx hx').resolve_right
    intro hp
    have := propagate hg (by omega) hp (2*k) (by omega) le_rfl
    omega

/-- 精确分类，两个方向都已证明，包含两种构造的存在性。 -/
theorem good_iff {k : ℕ} (hk : 2 ≤ k) (p : ℕ → ℕ) :
    Good k p ↔ First k p ∨ Second k p := by
  refine ⟨classify hk, fun h => ?_⟩
  have ha : Allowed k p := by
    intro x hx hu
    rcases h with h | h
    · exact Or.inr (Or.inl (h x hx hu))
    · rcases lt_or_eq_of_le hu with hl | rfl
      · exact Or.inl (h.2 x hx hl)
      · exact Or.inr (Or.inr h.1)
  refine ⟨ha, fun d => ⟨?_, in_range hk ha⟩⟩
  intro hd
  by_cases h1 : d = 2*k+1
  · exact Or.inl h1
  right
  by_cases h2 : d = 2*k
  · exact Or.inl h2
  right
  by_cases h3 : d < k
  · exact Or.inl ⟨d+1, by omega, by omega, by omega⟩
  right
  rcases h with h | h
  · refine ⟨d+1, by omega, by omega, ?_⟩
    rw [h (d+1) (by omega) (by omega)]
    omega
  · by_cases h4 : d = k
    · refine ⟨2*k, by omega, le_rfl, ?_⟩
      rw [h.1]
      omega
    · refine ⟨d, by omega, by omega, ?_⟩
      rw [h.2 d (by omega) (by omega), Nat.sub_zero]

/-- 两个合法配置如果保留任意一片可动叶子的父节点，就保留了全部父节点。 -/
theorem rigid {k : ℕ} (hk : 2 ≤ k) {p q : ℕ → ℕ} (hp : Good k p) (hq : Good k q)
    {x : ℕ} (hx : k < x) (hx' : x ≤ 2*k) (he : p x = q x) :
    ∀ y, k < y → y ≤ 2*k → p y = q y := by
  have hs {f : ℕ → ℕ} (h : Second k f) (u : ℕ) (hl : k < u) (hu : u ≤ 2*k) :
      f u = if u = 2*k then k else 0 := by
    split
    · subst u
      exact h.1
    · exact h.2 _ hl (by omega)
  rcases (good_iff hk p).mp hp with h | h <;> rcases (good_iff hk q).mp hq with g | g
  · exact fun y hy hu => (h y hy hu).trans (g y hy hu).symm
  · rw [h x hx hx', hs g x hx hx'] at he
    split at he <;> omega
  · rw [g x hx hx', hs h x hx hx'] at he
    split at he <;> omega
  · exact fun y hy hu => (hs h y hy hu).trans (hs g y hy hu).symm

/-- 任意 k ≥ 2 都有一对合法配置，全部 k 处不同。 -/
theorem witnesses {k : ℕ} (hk : 2 ≤ k) :
    ∃ p q, Good k p ∧ Good k q ∧ ∀ x, k < x → x ≤ 2*k → p x ≠ q x := by
  refine ⟨fun _ => 1, fun x => if x = 2*k then k else 0,
    (good_iff hk _).mpr (Or.inl (fun _ _ _ => rfl)), ?_, ?_⟩
  · refine (good_iff hk _).mpr (Or.inr ⟨by simp, ?_⟩)
    intro x _ hx
    simp [ne_of_lt hx]
  · intro x _ _
    change 1 ≠ (if x = 2*k then k else 0)
    split <;> omega

#print axioms good_iff
#print axioms rigid
#print axioms witnesses

end UnboundedTransfer
