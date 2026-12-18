module
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.Linarith

/-! A bound on the permanent from the squared lengths of sign inputs.
The empty matrix has permanent one. -/
@[expose] public section
noncomputable section
namespace Theory.SubstringPermanent

open Finset

variable {I : Type} [Fintype I] [DecidableEq I]

private def sign (s : I → Bool) (j : I) : ℝ := if s j then -1 else 1

omit [Fintype I] [DecidableEq I] in
private theorem sign_sq (s : I → Bool) (j : I) : sign s j ^ 2 = 1 := by
  unfold sign
  split <;> norm_num

/-- Pair the sign vectors that differ in an omitted column. -/
private theorem cancel (f : I → I) (j : I) (omitCol : ∀ i, f i ≠ j) :
    ∑ s : I → Bool, (∏ i, sign s i) * ∏ i, sign s (f i) = 0 := by
  let flip (s : I → Bool) := Function.update s j (!(s j))
  have invol : Function.Involutive flip := by
    intro s
    simp [flip, Function.update_idem, Function.update_eq_self]
  let term (s : I → Bool) := (∏ i, sign s i) * ∏ i, sign s (f i)
  have neg : ∑ s, term s = ∑ s, -(term s) := by
    refine Fintype.sum_bijective flip invol.bijective term (fun s => -(term s)) ?_
    intro s
    have tail : (∏ i ∈ univ.erase j, sign (flip s) i) =
        ∏ i ∈ univ.erase j, sign s i := by
      refine prod_congr rfl fun i hi => ?_
      simp only [sign, flip, Function.update_of_ne (mem_erase.mp hi).1]
    have fixed : (∏ i, sign (flip s) (f i)) = ∏ i, sign s (f i) := by
      refine prod_congr rfl fun i _ => ?_
      simp only [sign, flip, Function.update_of_ne (omitCol i)]
    unfold term
    rw [fixed, ← mul_prod_erase _ (sign s) (mem_univ j),
      ← mul_prod_erase _ (sign (flip s)) (mem_univ j), tail]
    cases h : s j <;> simp [sign, flip, h]
  rw [sum_neg_distrib] at neg
  change (∑ s, term s) = 0
  linarith

/-- Expand the product by choosing a column in each row. Only permutations
survive averaging against the product of the signs. -/
private theorem extract (A : I → I → ℝ) :
    (∑ s : I → Bool, (∏ j, sign s j) * ∏ i, ∑ j, A i j * sign s j) =
      (Fintype.card (I → Bool) : ℝ) * ∑ σ : Equiv.Perm I, ∏ i, A i (σ i) := by
  simp_rw [Fintype.prod_sum (κ := fun _ : I => I) (fun i j => A i j * sign _ j), mul_sum]
  rw [sum_comm]
  symm
  refine Fintype.sum_of_injective (fun σ : Equiv.Perm I => (σ : I → I))
    (fun _ _ h => Equiv.ext fun i => congrFun h i) _ _ ?_ ?_
  · intro f hf
    have miss : ¬Function.Surjective f :=
      fun surj => hf ⟨Equiv.ofBijective f surj.bijective_of_finite, rfl⟩
    unfold Function.Surjective at miss
    push Not at miss
    obtain ⟨j, hj⟩ := miss
    simp_rw [prod_mul_distrib]
    calc
      _ = (∏ i, A i (f i)) * ∑ s : I → Bool, (∏ i, sign s i) * ∏ i, sign s (f i) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ = 0 := by rw [cancel f j hj, mul_zero]
  · intro σ
    have constant (s : I → Bool) :
        (∏ j, sign s j) * (∏ i, A i (σ i) * sign s (σ i)) = ∏ i, A i (σ i) := by
      rw [prod_mul_distrib, Equiv.prod_comp σ (sign s), mul_left_comm, ← sq, ← prod_pow,
        prod_eq_one (fun j _ => sign_sq s j), mul_one]
    simp only [constant, sum_const, card_univ, nsmul_eq_mul]

omit [DecidableEq I] in
private theorem product_bound (u : I → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∑ i, (u i)^2 ≤ (Fintype.card I : ℝ)*q) :
    (∏ i, u i)^2 ≤ q^Fintype.card I := by
  cases isEmpty_or_nonempty I with
  | inl empty => simp
  | inr nonempty =>
    have size : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have am := Real.geom_mean_le_arith_mean univ (fun _ : I => 1) (fun i => u i ^ 2)
      (fun _ _ => zero_le_one) (by simpa using size) (fun i _ => sq_nonneg _)
    simp only [Real.rpow_one, one_mul, prod_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at am
    rw [← Real.rpow_natCast q (Fintype.card I)]
    apply (Real.rpow_inv_le_iff_of_pos (sq_nonneg _) hq size).mp
    exact am.trans ((div_le_iff₀ size).mpr (h.trans_eq (mul_comm _ _)))

/-- If the average squared row response to every real sign vector is at
most q, then the squared permanent is bounded by q to the matrix size. -/
theorem bound {I : Type} [Fintype I] [DecidableEq I] (A : I → I → ℝ) (q : ℝ) (hq : 0 ≤ q)
    (h : ∀ z : I → ℝ, (∀ j, (z j)^2 = 1) →
      (∑ i, (∑ j, A i j * z j)^2) ≤ (Fintype.card I : ℝ)*q) :
    (∑ σ : Equiv.Perm I, ∏ i, A i (σ i))^2 ≤ q^Fintype.card I := by
  let g (s : I → Bool) := ∏ i, ∑ j, A i j * sign s j
  have rows (s : I → Bool) : g s ^ 2 ≤ q^Fintype.card I :=
    product_bound _ q hq (h (sign s) (sign_sq s))
  let N := (Fintype.card (I → Bool) : ℝ)
  have pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have signs (s : I → Bool) : (∏ i, sign s i)^2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one fun i _ => sign_sq s i
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun s : I → Bool => ∏ j, sign s j) g
  simp only [signs, sum_const, card_univ, nsmul_eq_mul, mul_one] at cs
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  calc
    _ = (N * ∑ σ : Equiv.Perm I, ∏ i, A i (σ i))^2 := (mul_pow _ _ _).symm
    _ = (∑ s : I → Bool, (∏ j, sign s j) * g s)^2 := by rw [← extract A]
    _ ≤ N * ∑ s, g s ^ 2 := cs
    _ ≤ N * ∑ _s : I → Bool, q^Fintype.card I :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => rows s) pos.le
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, sq, mul_assoc]

end Theory.SubstringPermanent
