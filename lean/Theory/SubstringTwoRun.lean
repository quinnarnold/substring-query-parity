module
public import Theory.SubstringTwoBlock
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterating two-endpoint phase queries

At round j take the b positions immediately to the left and the b
positions immediately to the right of the current central interval.
Each of the b² new intervals contains that central interval in its
interior. Their union enlarges it by b bits on each side.

The uniform initial amplitude gains a factor b/2 at each round on a
candidate passing the four tests for every endpoint pair. Measuring
the surviving candidate gives a lower bound on its recovery probability.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTwoRun

open Finset SubstringTwoBlock SubstringPrefix SubstringQuantum SubstringParity
  SubstringTransfer

variable {n t b : ℕ}

/-! ## Endpoint positions -/

private theorem width (j : Fin t) :
    (t-j.val)*b = (t-1-j.val)*b + b := by
  rw [show t-j.val = t-1-j.val+1 by omega, Nat.succ_mul]

private theorem left_bound (j : Fin t) (u : Fin b) :
    (t-1-j.val)*b + u.val < (t-j.val)*b := by
  rw [width j]
  exact Nat.add_lt_add_left u.isLt _

private theorem right_bound (fit : 2*(t*b) < n) (j : Fin t) (v : Fin b) :
    n-(t-j.val)*b + v.val < n-(t-1-j.val)*b := by
  have h := Nat.mul_le_mul_right b (Nat.sub_le t j.val)
  have w := width (b := b) j
  omega

/-- The left endpoint, indexed by the first coordinate of the pair. -/
def l (fit : 2*(t*b) < n) (j : Fin t) (a : A b) : Fin n :=
  ⟨(t-1-j.val)*b + a.1.val, by
    have h := Nat.mul_le_mul_right b (Nat.sub_le t j.val)
    have e := left_bound j a.1
    omega⟩

/-- The right endpoint, indexed by the second coordinate of the pair. -/
def r (fit : 2*(t*b) < n) (j : Fin t) (a : A b) : Fin n :=
  ⟨n-(t-j.val)*b + a.2.val, by exact (right_bound fit j a.2).trans_le (Nat.sub_le _ _)⟩

theorem l_lt (fit : 2*(t*b) < n) (j : Fin t) (a : A b) :
    (l fit j a).val < t*b :=
  (left_bound j a.1).trans_le (Nat.mul_le_mul_right b (Nat.sub_le t j.val))

theorem le_r (fit : 2*(t*b) < n) (j : Fin t) (a : A b) :
    n-t*b ≤ (r fit j a).val :=
  (Nat.sub_le_sub_left (Nat.mul_le_mul_right b (Nat.sub_le t j.val)) n).trans
    (Nat.le_add_right _ _)

private theorem ordered (fit : 2*(t*b) < n) (j : Fin t) (a : A b) :
    l fit j a < r fit j a := by
  have hl := l_lt fit j a
  have hr := le_r fit j a
  omega

private theorem distinct (fit : 2*(t*b) < n) (j : Fin t) :
    Function.Injective (fun a => (l fit j a, r fit j a)) := by
  intro a c h
  obtain ⟨hl, hr⟩ := Prod.mk.inj h
  exact Prod.ext (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hl)))
    (Fin.ext (Nat.add_left_cancel (congrArg Fin.val hr)))

/-! ## The central interval after a partial run -/

/-- The vector depends only on the central bits after removing d bits
from either end. -/
private def Center (d : ℕ) (w : X n → ℝ) : Prop :=
  ∀ x z : X n, (∀ k : Fin n, d ≤ k.val → k.val < n-d → x k = z k) → w x = w z

/-- The old central interval lies strictly between every new pair. -/
private theorem prior (fit : 2*(t*b) < n) (j : Fin t) {w : X n → ℝ}
    (hw : Center ((t-j.val)*b) w) :
    ∀ (x z : X n) a, (∀ k, l fit j a < k → k < r fit j a → x k = z k) → w x = w z := by
  intro x z a h
  apply hw
  intro k hi hj
  exact h k ((left_bound j a.1).trans_le hi) (hj.trans_le (Nat.le_add_right _ a.2.val))

/-- All new intervals lie within the enlarged central interval. -/
private theorem enlarge (fit : 2*(t*b) < n) (j : Fin t) {w : X n → ℝ}
    (hw : ∀ x z : X n, (∀ a k, l fit j a ≤ k → k ≤ r fit j a → x k = z k) → w x = w z) :
    Center ((t-(j.val+1))*b) w := by
  rw [show t-(j.val+1) = t-1-j.val by omega]
  intro x z h
  apply hw
  intro a k hi hj
  exact h k ((Nat.le_add_right _ a.1.val).trans hi)
    (lt_of_le_of_lt (show k.val ≤ (r fit j a).val from hj) (right_bound fit j a.2))

private def uniform (n : ℕ) : X n → ℝ := fun _ => (Real.sqrt ((2:ℝ)^n))⁻¹

private theorem normalized (n : ℕ) : weight (uniform n) = 1 := by
  simp [weight, uniform, X, inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^n)]

private def Hits (fit : 2*(t*b) < n) (label : X n → A b → Fin t → Question n)
    (y : Question n → Bool) (x : X n) : Prop :=
  ∀ j a, y (label x a j) = true ∧
    y (label (flipBit (l fit j a) x) a j) = false ∧
    y (label (flipBit (r fit j a) x) a j) = false ∧
    y (label (flipBit (l fit j a) (flipBit (r fit j a) x)) a j) = false

/-- The list is fixed before seeing any answers. Its output depends
only on the growing central interval, even for arbitrary answer arrays. -/
private theorem iterate (hb : 0 < b) (fit : 2*(t*b) < n)
    (label : X n → A b → Fin t → Question n)
    (hlab : ∀ (x z : X n) a j, (∀ k, l fit j a ≤ k → k ≤ r fit j a → x k = z k) →
      label x a j = label z a j) (m : ℕ) (hm : m ≤ t) :
    ∃ ss : List (Step (Question n) (X n) (J n b)), ss.length = m ∧ ∀ y,
      Center ((t-m)*b) (run ss y (uniform n)) ∧
      ∀ x, Hits fit label y x → run ss y (uniform n) x = uniform n x * ((b:ℝ)/2)^m := by
  induction m with
  | zero =>
    exact ⟨[], rfl, fun _ => ⟨fun _ _ _ => rfl, fun _ _ => by simp [run_nil]⟩⟩
  | succ m ih =>
    let j : Fin t := ⟨m, hm⟩
    obtain ⟨ss, len, old⟩ := ih (Nat.le_of_succ_le hm)
    obtain ⟨s, hs⟩ := step (l fit j) (r fit j) hb (ordered fit j) (distinct fit j)
      (fun x a => label x a j) (fun x z a => hlab x z a j)
    refine ⟨ss ++ [s], by simp [len], fun y => ?_⟩
    rw [run_append, run_cons, run_nil]
    obtain ⟨central, gain⟩ := old y
    obtain ⟨locality, amp⟩ := hs y _ (prior fit j central)
    refine ⟨enlarge fit j locality, fun x hx => ?_⟩
    rw [amp x (hx j), gain x hx, pow_succ]
    ring

/-- Measure the successful branch after t rounds of expanding both ends.
A candidate accepted at every pair, with all endpoint variants rejected,
gains a factor (b/2)² in probability per round. -/
theorem recover (hb : 0 < b) (ht : 0 < t) (fit : 2*(t*b) < n)
    (label : X n → A b → Fin t → Question n)
    (hlab : ∀ (x z : X n) a j, (∀ k, l fit j a ≤ k → k ≤ r fit j a → x k = z k) →
      label x a j = label z a j) :
    ∃ p : Procedure (Question n) (J n b ⊕ X n) (X n) t, ∃ v, mass v = 1 ∧
      ∀ (y : Question n → Bool) (x : X n),
        (∀ j a, y (label x a j) = true ∧
          y (label (flipBit (l fit j a) x) a j) = false ∧
          y (label (flipBit (r fit j a) x) a j) = false ∧
          y (label (flipBit (l fit j a) (flipBit (r fit j a) x)) a j) = false) →
        ((b:ℝ)/2)^(2*t) / (2:ℝ)^n ≤ p.prob v y (· = x) := by
  obtain ⟨ss, len, hs⟩ := iterate hb fit label hlab t le_rfl
  let x₀ : X n := fun _ => false
  have : Nonempty (Question n) := ⟨label x₀ (⟨0,hb⟩,⟨0,hb⟩) ⟨0,ht⟩⟩
  have compiled := compileCandidate (W := J n b ⊕ X n) .inr .inl x₀ ss
    (uniform n) (normalized n) id
  rw [len] at compiled
  obtain ⟨p, v, hv, hp⟩ := compiled
  refine ⟨p, v, hv, fun y x hx => le_trans ?_ (hp y x)⟩
  rw [(hs y).2 x hx, uniform, mul_pow, inv_pow, Real.sq_sqrt (by positivity),
    ← pow_mul, Nat.mul_comm t 2]
  exact le_of_eq ((div_eq_mul_inv _ _).trans (mul_comm _ _))

end Theory.SubstringTwoRun
end
end
