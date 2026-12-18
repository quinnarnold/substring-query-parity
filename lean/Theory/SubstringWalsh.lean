module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The Walsh matrix on selected rows and columns

Columns are orthogonal when all rows are retained. Restriction to distinct
rows can only decrease the sum of squares.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringWalsh
open Finset

abbrev W (h : ℕ) := Fin h → ZMod 2

theorem card_W (h : ℕ) : Fintype.card (W h) = 2^h := by
  rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]

variable {h : ℕ}

def H (u v : W h) : ℝ := if dotProduct u v = 1 then -1 else 1

theorem sq (u v : W h) : H u v ^ 2 = 1 := by
  unfold H
  split <;> simp

private def sign (a : ZMod 2) : ℝ := if a = 1 then -1 else 1

private theorem bits : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide

private theorem sign_add (a b : ZMod 2) : sign (a+b) = sign a * sign b := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;>
    simp [sign, show (1 : ZMod 2) + 1 = 0 by decide]

private theorem opposite {a b : ZMod 2} (ne : a ≠ b) : sign a * sign b = -1 := by
  rcases bits a with rfl|rfl <;> rcases bits b with rfl|rfl <;> simp_all [sign]

private theorem shift (u a : W h) (j : Fin h) :
    H (u + Pi.single j 1) a = H u a * sign (a j) := by
  unfold H
  rw [add_dotProduct, single_dotProduct, one_mul]
  exact sign_add _ _

/-- Translating rows in a coordinate where the two columns differ
negates their product and permutes the terms of the inner product. -/
theorem orthogonal {a b : W h} (ne : a ≠ b) :
    ∑ u : W h, H u a * H u b = 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp ne
  let e := Equiv.addRight (Pi.single j 1 : W h)
  have flip (u : W h) : H (e u) a * H (e u) b = -(H u a * H u b) := by
    simp only [e, Equiv.coe_addRight]
    rw [shift, shift, mul_mul_mul_comm, opposite hj, mul_neg_one]
  have same := Equiv.sum_comp e (fun u => H u a * H u b)
  simp only [flip, sum_neg_distrib] at same
  exact neg_eq_self.mp same

/-- The embeddings may select different index sets. The calculation
also covers the empty sum and the one-row matrix in dimension zero. -/
theorem bound {I : Type} [Fintype I] (row col : I ↪ W h) (z : I → ℝ)
    (hz : ∀ j, (z j)^2 = 1) :
    (∑ i, (∑ j, H (row i) (col j) * z j)^2) ≤
      (Fintype.card I : ℝ) * Fintype.card (W h) := by
  let f (u : W h) (j : I) := H u (col j) * z j
  have diag (u : W h) (j : I) : f u j * f u j = 1 := by
    rw [← pow_two]
    unfold f
    rw [mul_pow, sq, hz, one_mul]
  have off (i j : I) (ne : i ≠ j) : ∑ u : W h, f u i * f u j = 0 := by
    calc
      _ = (∑ u : W h, H u (col i) * H u (col j)) * (z i * z j) := by
        rw [sum_mul]
        exact sum_congr rfl (fun _ _ => mul_mul_mul_comm _ _ _ _)
      _ = _ := by rw [orthogonal (col.injective.ne ne), zero_mul]
  calc
    _ = ∑ u ∈ univ.map row, (∑ j, f u j)^2 := (sum_map univ row _).symm
    _ ≤ ∑ u : W h, (∑ j, f u j)^2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ u : W h, ∑ i, ∑ j, f u i * f u j := by simp only [pow_two, sum_mul_sum]
    _ = ∑ i, ∑ j, ∑ u : W h, f u i * f u j := by
      rw [sum_comm]
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ _i : I, (Fintype.card (W h) : ℝ) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_eq_single_of_mem i hi (fun j _ ne => off i j ne.symm)]
      simp [diag]
    _ = _ := by simp

end Theory.SubstringWalsh
end
end
