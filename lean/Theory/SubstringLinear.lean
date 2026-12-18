module
public import Theory.SubstringCrux
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extracting the linear part in a separate block of variables

Give every coordinate of the right block the same phase. A square-free
monomial has phase degree one precisely when the right block of its
support is a singleton. Its contribution is then recovered by the
corresponding unit-vector difference.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringLinear

open Finset SubstringCrux
open scoped Classical ComplexConjugate

variable {I X : Type}

def unit (s : X) (t : X) : ℂ := if t = s then 1 else 0

def diff (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (z : I → ℂ) (s : X) :=
  multi S a (Sum.elim z (unit s)) - multi S a (Sum.elim z 0)

private theorem singleton_part [Fintype X] (T : Finset X) (u : X → ℂ) :
    ∑ s, u s * ((∏ t ∈ T, unit s t) - ∏ t ∈ T, (0 : X → ℂ) t) =
      if T.card = 1 then ∏ t ∈ T, u t else 0 := by
  by_cases empty : T = ∅
  · simp [empty]
  by_cases one : T.card = 1
  · obtain ⟨t,rfl⟩ := card_eq_one.mp one
    simp [unit,mul_ite]
  rw [ite_eq_right one]
  refine sum_eq_zero (fun s _ => ?_)
  have outside : ¬ T ⊆ {s} := by
    intro h
    exact one (card_eq_one.mpr ⟨s,(subset_singleton_iff.mp h).resolve_left empty⟩)
  obtain ⟨t,ht,ne⟩ := not_subset.mp outside
  have miss : unit s t = 0 := ite_eq_right (by simpa using ne)
  rw [prod_eq_zero ht miss,prod_eq_zero (f := (0 : X → ℂ)) ht rfl,sub_zero,mul_zero]

private def left (a : Finset (I ⊕ X) → ℂ) (z : I → ℂ) (T : Finset (I ⊕ X)) :=
  a T * ∏ i ∈ T.toLeft, z i

private theorem blocks (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (z : I → ℂ) (u : X → ℂ) :
    multi S a (Sum.elim z u) = ∑ T ∈ S, left a z T * ∏ t ∈ T.toRight, u t := by
  unfold multi
  refine sum_congr rfl fun T _ => ?_
  rw [prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp only [Sum.elim_inl,Sum.elim_inr,left,mul_assoc]

private theorem differences [Fintype X] (S : Finset (Finset (I ⊕ X)))
    (a : Finset (I ⊕ X) → ℂ) (z : I → ℂ) (u : X → ℂ) :
    ∑ s, u s * diff S a z s =
      ∑ T ∈ S with T.toRight.card = 1, left a z T * ∏ t ∈ T.toRight, u t := by
  simp only [diff,blocks,← sum_sub_distrib,mul_sum]
  rw [sum_comm,sum_filter]
  refine sum_congr rfl fun T _ => ?_
  calc
    _ = left a z T * ∑ s, u s * ((∏ t ∈ T.toRight, unit s t) -
        ∏ t ∈ T.toRight, (0 : X → ℂ) t) := by
      rw [mul_sum]
      refine sum_congr rfl fun _ _ => ?_
      ring
    _ = _ := by rw [singleton_part,mul_ite,mul_zero]

/-- Multiplication by the conjugate phase makes the linear mode constant.
The finite averaging lemma eliminates each remaining mode. -/
private theorem extract {A : Type} (S : Finset A) (c : A → ℂ) (n : A → ℕ) (K : ℝ)
    (circle : ∀ w : ℂ, ‖w‖ = 1 → ‖∑ T ∈ S, c T * w^(n T)‖ ≤ K) :
    ‖∑ T ∈ S with n T = 1, c T‖ ≤ K := by
  let f (T : A) (w : ℂ) := w^(n T) * conj (w^1)
  have mult (T : A) (x y : ℂ) : f T (x*y) = f T x * f T y := by
    simp only [f,mul_pow,map_mul]
    ring
  refine removeModes (fun w : ℂ => ‖w‖ = 1) ⟨1,norm_one⟩
    (fun x y hx hy => by rw [norm_mul,hx,hy,one_mul]) f mult
    (S.filter fun T => ¬ n T = 1) c _ _ ?_ ?_
  · exact fun T hT => phaseFlip (mem_filter.mp hT).2
  intro w hw
  have keep : (∑ T ∈ S with n T = 1, c T) =
      ∑ T ∈ S with n T = 1, c T * f T w := by
    refine sum_congr rfl fun T hT => ?_
    simp [f,(mem_filter.mp hT).2,Complex.mul_conj',hw]
  rw [keep,sum_filter_add_sum_filter_not]
  have e : (∑ T ∈ S, c T * f T w) = (∑ T ∈ S, c T * w^(n T)) * conj (w^1) := by
    rw [sum_mul]
    simp only [f,mul_assoc]
  rw [e,norm_mul,Complex.norm_conj,pow_one,hw,mul_one]
  exact circle w hw

/-- An arbitrary bounded linear combination of the unit differences
obeys the same polydisc estimate independently of the block sizes. -/
theorem linear [Fintype I] [Fintype X]
    (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ T ∈ S, T.card ≤ d)
    (bounded : ∀ x : I ⊕ X → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ 2)
    (b : ℕ) (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1+2^b)
    (u : X → ℂ) (hu : ∀ s, ‖u s‖ ≤ 1) :
    ‖∑ s, u s * diff S a z s‖ ≤ (32*(2+2^b) : ℝ)^d := by
  rw [differences]
  refine extract S (fun T => left a z T * ∏ s ∈ T.toRight, u s)
    (fun T => T.toRight.card) _ ?_
  intro w hw
  have expand : (∑ T ∈ S, (left a z T * ∏ s ∈ T.toRight, u s) * w^T.toRight.card) =
      multi S a (Sum.elim z (fun s => w*u s)) := by
    rw [blocks]
    refine sum_congr rfl fun T _ => ?_
    rw [prod_mul_distrib,prod_const]
    ring
  rw [expand]
  have radius (j : I ⊕ X) : ‖Sum.elim z (fun s => w*u s) j‖ ≤ 1+2^b := by
    cases j with
    | inl i => exact hz i
    | inr s =>
      rw [Sum.elim_inr,norm_mul,hw,one_mul]
      exact (hu s).trans (le_add_of_nonneg_right (by positivity))
  apply (polydisc S a d hdeg 2 (by norm_num) bounded (1+2^b) (by positivity) _ radius).trans
  calc
    _ ≤ (4:ℝ)^d * (8*((1+2^b)+1))^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (2:ℝ)*2 = 4 by norm_num]
      exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt hd)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end Theory.SubstringLinear
end
end
