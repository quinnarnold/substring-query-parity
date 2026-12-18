module
public import Theory.SubstringCosts

/-!
# Leaf bound for randomized word recovery

Each leaf of a deterministic tree reports a single candidate. Summing
success over the hidden words and averaging over the classical mixture
therefore gives the same bound as counting leaves of one tree.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringLeaves

open Finset SubstringParity SubstringUpper
open scoped Classical

/-- Each leaf can recover at most one input, with the weight of its tree. -/
private theorem tree {I A X : Type} [Fintype X] (D : Tree I A) (Y : X → I → Bool)
    (out : A → X) (w : ℝ) (hw : 0 ≤ w) :
    (∑ x, if out (D.run (Y x)) = x then w else 0) ≤ (2 : ℝ) ^ D.depth * w := by
  induction D with
  | leaf a =>
    rw [sum_eq_single_of_mem (out a) (mem_univ _)]
    · simp [Tree.run, Tree.depth]
    · intro x _ h
      simp [Tree.run, Ne.symm h]
  | branch q yes no ihy ihn =>
    have upper {k : ℕ} (h : k ≤ max yes.depth no.depth) :
        (2 : ℝ) ^ k * w ≤ 2 ^ max yes.depth no.depth * w :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) hw
    refine le_trans ?_ ((add_le_add (ihy.trans (upper (le_max_left _ _)))
      (ihn.trans (upper (le_max_right _ _)))).trans_eq ?_)
    · rw [← sum_add_distrib]
      refine sum_le_sum fun x _ => ?_
      rw [Tree.run]
      split
      · exact le_add_of_nonneg_right (ite_nonneg hw le_rfl)
      · exact le_add_of_nonneg_left (ite_nonneg hw le_rfl)
    · rw [Tree.depth, pow_succ, mul_two, add_mul]

/-- Worst-case success p on all length-n words requires at least p times
the number of words in the leaf budget, also for randomized trees. -/
theorem bound {p : ℝ} {n t : ℕ}
    (h : t ∈ SubstringCosts.randomized (n := n) id (p - 1/2)) :
    p * (2 : ℝ) ^ n ≤ 2 ^ t := by
  obtain ⟨A, R, inst, w, D, out, hw, one, depth, success⟩ := h
  simp only [add_sub_cancel, id_eq] at success
  have total : p * (2 : ℝ) ^ n = ∑ _x : Word n, p := by
    simp [Word, mul_comm]
  rw [total]
  refine (sum_le_sum fun x _ => success x).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ r, (2 : ℝ) ^ t * w r := by
      refine sum_le_sum fun r _ => (tree (D r) oracle out (w r) (hw r)).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (depth r)) (hw r)
    _ = _ := by rw [← mul_sum, one, mul_one]

end Theory.SubstringLeaves
