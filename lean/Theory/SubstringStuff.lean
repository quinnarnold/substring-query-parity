module
public import Mathlib.Data.List.OfFn

/-!
# Zero insertion in a binary field

For k ≥ 2, insert
a zero after each complete group of k-1 data bits, even at field end.
A final incomplete group has no inserted zero. The definitions totalize
k = 0 and k = 1 by leaving the raw field unchanged.
-/

@[expose] public section
namespace Theory.SubstringStuff

/-- Physical index of the raw bit numbered i, starting at zero. -/
def pos (k i : ℕ) : ℕ := i + i / (k - 1)

/-- Raw index at a data position, by block number and offset. -/
def raw (k p : ℕ) : ℕ :=
  if 2 ≤ k then (k - 1) * (p / k) + p % k else p

/-- The first b bits of x with the field's fixed zeros inserted. -/
def bits (b k : ℕ) (x : ℕ → Bool) : List Bool :=
  List.ofFn fun p : Fin (pos k b) =>
    if 2 ≤ k ∧ p.val % k = k - 1 then false else x (raw k p.val)

@[simp] theorem length_bits (b k : ℕ) (x : ℕ → Bool) :
    (bits b k x).length = b + b / (k - 1) := by
  rw [bits, List.length_ofFn, pos]

theorem pos_strictMono (k : ℕ) : StrictMono (pos k) := by
  intro i j hij
  exact Nat.add_lt_add_of_lt_of_le hij (Nat.div_le_div_right hij.le)

variable {b k p i : ℕ} {x y : ℕ → Bool}

theorem pos_eq (hk : 2 ≤ k) (i : ℕ) :
    pos k i = k * (i / (k - 1)) + i % (k - 1) := by
  have h := Nat.succ_mul (k - 1) (i / (k - 1))
  rw [show (k - 1).succ = k by omega] at h
  rw [pos, h]
  have := Nat.div_add_mod i (k - 1)
  omega

theorem pos_mod (hk : 2 ≤ k) (i : ℕ) :
    pos k i % k = i % (k - 1) := by
  have := Nat.mod_lt i (show 0 < k - 1 by omega)
  rw [pos_eq hk, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : i % (k - 1) < k)]

@[simp] theorem raw_pos (k i : ℕ) : raw k (pos k i) = i := by
  by_cases hk : 2 ≤ k
  · have := Nat.mod_lt i (show 0 < k - 1 by omega)
    rw [raw, ite_eq_left hk, pos_mod hk, pos_eq hk, Nat.mul_add_div (by omega : 0 < k),
      Nat.div_eq_of_lt (by omega : i % (k - 1) < k), Nat.add_zero, Nat.div_add_mod]
  · simp [raw, pos, hk, show k - 1 = 0 by omega]

theorem pos_raw (hp : ¬ (2 ≤ k ∧ p % k = k - 1)) : pos k (raw k p) = p := by
  by_cases hk : 2 ≤ k
  · have hm := Nat.mod_lt p (show 0 < k by omega)
    have ne : p % k ≠ k - 1 := fun h => hp ⟨hk, h⟩
    have h : p % k < k - 1 := by omega
    rw [raw, ite_eq_left hk, pos_eq hk, Nat.mul_add_div (by omega : 0 < k - 1),
      Nat.div_eq_of_lt h, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt h,
      Nat.div_add_mod]
  · simp [raw, pos, hk, show k - 1 = 0 by omega]

theorem data (x : ℕ → Bool) (hi : i < b) :
    (bits b k x)[pos k i]? = some (x i) := by
  have hd : ¬ (2 ≤ k ∧ pos k i % k = k - 1) := by
    rintro ⟨hk, hm⟩
    rw [pos_mod hk] at hm
    have := Nat.mod_lt i (show 0 < k - 1 by omega)
    omega
  rw [bits, List.getElem?_ofFn, dite_eq_left (pos_strictMono k hi)]
  exact congrArg some ((ite_eq_right hd).trans (congrArg x (raw_pos k i)))

theorem inserted (hk : 2 ≤ k) (hp : p < (bits b k x).length)
    (hm : p % k = k - 1) : (bits b k x)[p]? = some false := by
  rw [bits, List.length_ofFn] at hp
  rw [bits, List.getElem?_ofFn, dite_eq_left hp]
  exact congrArg some (ite_eq_left (And.intro hk hm))

/-- The end of the block containing i lies in this length-k window. -/
theorem no_run (hk : 2 ≤ k) (hi : i + k ≤ (bits b k x).length) :
    ∃ j : ℕ, i ≤ j ∧ j < i + k ∧ (bits b k x)[j]? = some false := by
  let j := k * (i / k) + (k - 1)
  have he := Nat.div_add_mod i k
  have hm := Nat.mod_lt i (show 0 < k by omega)
  have h₁ : i ≤ j := by unfold j; omega
  have h₂ : j < i + k := by unfold j; omega
  refine ⟨j, h₁, h₂, inserted hk (h₂.trans_le hi) ?_⟩
  unfold j
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : k - 1 < k)]

/-- Agreement is needed only at raw bits visible at p. This covers
inserted zeros and also out-of-bounds questions. -/
theorem replay (agree : ∀ i, i < b → pos k i = p → x i = y i) :
    (bits b k x)[p]? = (bits b k y)[p]? := by
  rw [bits, bits, List.getElem?_ofFn, List.getElem?_ofFn]
  by_cases hp : p < pos k b
  · rw [dite_eq_left hp, dite_eq_left hp]
    apply congrArg some
    by_cases hz : 2 ≤ k ∧ p % k = k - 1
    · exact (ite_eq_left hz).trans (ite_eq_left hz).symm
    have e := pos_raw hz
    have h : raw k p < b := by
      apply Nat.lt_of_not_ge
      intro hn
      have hle : pos k b ≤ pos k (raw k p) := Nat.add_le_add hn (Nat.div_le_div_right hn)
      exact hp.not_ge (hle.trans_eq e)
    exact (ite_eq_right hz).trans ((agree _ h e).trans (ite_eq_right hz).symm)
  · rw [dite_eq_right hp, dite_eq_right hp]

/-- A physical fragment reads exactly the raw indices whose positions
belong to the fragment, even when an endpoint is at an inserted zero. -/
theorem interval_iff {l r : ℕ} :
    (∀ p, l ≤ p → p < r → (bits b k x)[p]? = (bits b k y)[p]?) ↔
      ∀ i, i < b → l ≤ pos k i → pos k i < r → x i = y i := by
  constructor
  · intro h i hi hl hr
    have he := h _ hl hr
    rw [data x hi, data y hi] at he
    exact Option.some.inj he
  · intro h p hl hr
    apply replay
    rintro i hi rfl
    exact h i hi hl hr

end Theory.SubstringStuff
