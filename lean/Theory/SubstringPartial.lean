module
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Conditioning a signed permutation sum on prescribed entries

Fix a completion of the prescription. Every other completion is obtained
by permuting the free rows before applying that completion. The fixed
rows contribute a constant sign. This leaves a square minor whose
columns are the images of the free rows under the chosen completion.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringPartial

open Finset
open scoped Classical

variable {U : Type} [Fintype U] [DecidableEq U]

def accept (R : U → U → Prop) (p : Equiv.Perm U) := ∀ i j, R i j → p i = j

def choices (R : U → U → Prop) : Finset (Equiv.Perm U) := univ.filter (accept R)

def free (R : U → U → Prop) (i : U) := ∀ j, ¬ R i j

def complete (R : U → U → Prop) (p₀ : Equiv.Perm U) :
    Equiv.Perm (Subtype (free R)) ↪ Equiv.Perm U where
  toFun σ := p₀ * Equiv.Perm.ofSubtype σ
  inj' _ _ e := Equiv.Perm.ofSubtype_injective (mul_left_cancel e)

theorem completions {R : U → U → Prop} {p₀ : Equiv.Perm U} (h₀ : accept R p₀) :
    choices R = univ.map (complete R p₀) := by
  ext p
  rw [choices, mem_filter, and_iff_right (mem_univ _), mem_map]
  constructor
  · intro hp
    let f := p₀⁻¹ * p
    have moved (i) (h : f i ≠ i) : free R i := by
      intro j hij
      apply h
      change p₀.symm (p i) = i
      rw [hp i j hij, ← h₀ i j hij, Equiv.symm_apply_apply]
    have stable (i) : free R (f i) ↔ free R i := by
      by_cases e : f i = i
      · rw [e]
      · exact iff_of_true (moved _ (fun h => e (f.injective h))) (moved _ e)
    refine ⟨f.subtypePerm stable, mem_univ _, ?_⟩
    change p₀ * Equiv.Perm.ofSubtype (f.subtypePerm stable) = p
    rw [Equiv.Perm.ofSubtype_subtypePerm stable moved]
    exact mul_inv_cancel_left p₀ p
  · rintro ⟨σ, _, rfl⟩ i j hij
    change p₀ (Equiv.Perm.ofSubtype σ i) = j
    rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ (fun h => h j hij)]
    exact h₀ i j hij

/-- Each extra factor in the larger factorial is at most n. -/
theorem factorial_scale {k n : ℕ} (h : k ≤ n) :
    (n : ℝ)^k * n.factorial ≤ (n : ℝ)^n * k.factorial := by
  have aux (j : ℕ) (hk : k ≤ j) (hj : j ≤ n) :
      (n : ℝ)^k * j.factorial ≤ (n : ℝ)^j * k.factorial := by
    induction j, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, mul_left_comm, pow_succ', mul_assoc]
      exact mul_le_mul (Nat.cast_le.mpr hj) (ih (by omega)) (by positivity) (by positivity)
  exact aux n h le_rfl

/-- A bound on the permanent of every square minor implies a bound
on the signed sum for arbitrary partial prescriptions, including
incompatible ones. No division by the number of completions is needed. -/
theorem bound (H : U → U → ℝ) (hs : ∀ u v, H u v ^ 2 = 1)
    (minor : ∀ (I : Type) [Fintype I] [DecidableEq I] (row col : I ↪ U),
      (∑ σ : Equiv.Perm I, ∏ i, H (row i) (col (σ i)))^2 ≤
        (Fintype.card U : ℝ)^Fintype.card I)
    (R : U → U → Prop) :
    (∑ p ∈ choices R, ∏ i, H i (p i))^2 * (Nat.factorial (Fintype.card U) : ℝ) ≤
      (Fintype.card U : ℝ)^Fintype.card U * (choices R).card := by
  by_cases hn : (choices R).Nonempty
  · obtain ⟨p₀, hp⟩ := hn
    have h₀ : accept R p₀ := (mem_filter.mp hp).2
    let I := Subtype (free R)
    let row : I ↪ U := Function.Embedding.subtype (free R)
    let col : I ↪ U := row.trans p₀.toEmbedding
    let z := ∏ i : {i // ¬ free R i}, H i (p₀ i)
    have hz : z^2 = 1 := by
      unfold z
      rw [← prod_pow]
      simp [hs]
    have factor (σ : Equiv.Perm I) :
        (∏ i, H i (complete R p₀ σ i)) = (∏ i, H (row i) (col (σ i))) * z := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (free R) (fun i => H i (complete R p₀ σ i))]
      refine congrArg₂ (· * ·) (prod_congr rfl ?_) (prod_congr rfl ?_)
      · intro i _
        change H i (p₀ (Equiv.Perm.ofSubtype σ i)) = H i (p₀ (σ i))
        rw [Equiv.Perm.ofSubtype_apply_coe]
      · intro i _
        change H i (p₀ (Equiv.Perm.ofSubtype σ i)) = H i (p₀ i)
        rw [Equiv.Perm.ofSubtype_apply_of_not_mem σ i.property]
    rw [completions h₀, sum_map, card_map, card_univ, Fintype.card_perm]
    simp_rw [factor]
    rw [← sum_mul, mul_pow, hz, mul_one]
    exact (mul_le_mul_of_nonneg_right (minor I row col) (Nat.cast_nonneg _)).trans
      (factorial_scale (Fintype.card_subtype_le (free R)))
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Theory.SubstringPartial
end
end
