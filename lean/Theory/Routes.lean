module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Deterministic routing and the cost of discarding rare monomials. -/
@[expose] public section
noncomputable section
namespace Theory.Routes
open Finset

variable {V P X A : Type}

/-- Counts on nonterminal nodes. The predecessor lists are fixed by the setting.
Net starts can be negative at nodes where partial routes stop. -/
def Flow (pred : V → Finset V) (balance : V → ℤ) (out : V → ℕ) : Prop :=
  ∀ v, (out v : ℤ) = balance v + ∑ u ∈ pred v, (out u : ℤ)

theorem unique {pred : V → Finset V} (level : V → ℕ)
    (earlier : ∀ v, ∀ u ∈ pred v, level u < level v)
    {balance : V → ℤ} {f g : V → ℕ} (hf : Flow pred balance f) (hg : Flow pred balance g) :
    f = g := by
  suffices ∀ n, ∀ v, level v < n → f v = g v from
    funext fun v => this (level v + 1) v (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => exact fun v h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro v hv
    have eq : (f v : ℤ) = (g v : ℤ) := by
      rw [hf v, hg v]
      congr 1
      exact sum_congr rfl fun u hu =>
        congrArg Nat.cast (ih u ((earlier v u hu).trans_le (Nat.le_of_lt_succ hv)))
    exact_mod_cast eq


variable [Fintype X] [Fintype P] [Fintype A] [DecidableEq A]

/-- At most one active term per profile and a uniform upper bound on the
frequency of each term control the total squared error over all settings. -/
theorem rare (active : X → Finset A) (c : A → ℝ) (profile : A → P) (R : ℝ)
    (one : ∀ x, Set.InjOn profile ↑(active x))
    (few : ∀ a, ((univ.filter (fun x => a ∈ active x)).card : ℝ) ≤ R) :
    ∑ x, (∑ a ∈ active x, c a)^2 ≤
      (Fintype.card P : ℝ) * (R * ∑ a, (c a)^2) := by
  have localBound (x : X) : (∑ a ∈ active x, c a)^2 ≤
      (Fintype.card P : ℝ) * ∑ a ∈ active x, (c a)^2 := by
    have hcard : (active x).card ≤ Fintype.card P := by
      rw [← card_univ]
      exact card_le_card_of_injOn profile (fun _ _ => mem_univ _) (one x)
    have hcs := sum_mul_sq_le_sq_mul_sq (active x) (fun _ => (1 : ℝ)) c
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (sum_nonneg fun a _ => sq_nonneg (c a)))
  apply (sum_le_sum (s := univ) (fun x _ => localBound x)).trans
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  calc
    ∑ x, ∑ a ∈ active x, (c a)^2 =
        ∑ x, ∑ a, if a ∈ active x then (c a)^2 else 0 := by
          apply sum_congr rfl
          intro x _
          rw [← sum_filter]
          simp
    _ ≤ R * ∑ a, (c a)^2 := by
          rw [sum_comm, mul_sum]
          refine sum_le_sum fun a _ => ?_
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (few a) (sq_nonneg _)

/-- In an acyclic deterministic network the node counts of an enabled
monomial identify its edge exponents. Sharing the source and stop
profile forces equality of all node counts. -/
theorem discard (active : X → Finset A) (c : A → ℝ) (profile : A → P) (R : ℝ)
    (level : V → ℕ) (pred : X → V → Finset V) (balance : P → V → ℤ)
    (out : A → V → ℕ)
    (earlier : ∀ x v, ∀ u ∈ pred x v, level u < level v)
    (route : ∀ x, ∀ a ∈ active x, Flow (pred x) (balance (profile a)) (out a))
    (edge : ∀ x, Set.InjOn out ↑(active x))
    (few : ∀ a, ((univ.filter (fun x => a ∈ active x)).card : ℝ) ≤ R) :
    ∑ x, (∑ a ∈ active x, c a)^2 ≤
      (Fintype.card P : ℝ) * (R * ∑ a, (c a)^2) := by
  refine rare active c profile R ?_ few
  intro x a ha b hb hab
  apply edge x ha hb
  have left := route x a ha
  rw [hab] at left
  exact unique level (earlier x) left (route x b hb)

end Theory.Routes
