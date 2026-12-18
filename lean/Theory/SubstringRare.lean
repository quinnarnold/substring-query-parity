module
public import Theory.SubstringPrefix
public import Theory.SubstringUpper
public import Theory.SubstringTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# One full-word test for a rare family of inputs

An instrument picks one candidate uniformly. The usual bit oracle
compares that candidate with the entire hidden word. Equality yields
the desired output, and failure yields a fair bit. An empty family
uses a fair bit without a query.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRare

open Finset Theory.SubstringQuantum Theory.SubstringTransfer Theory.SubstringPrefix
  Theory.SubstringUpper Theory.SubstringParity
open scoped Classical

variable {I W O : Type*} [Fintype I] [Fintype W] {n t a : ℕ}

/-- A classical uniform random choice, realized as one quantum instrument
with identical scalar operators and a separate continuation per index. -/
theorem uniform {Z : Type} [Fintype Z] [Nonempty Z] (p : Z → Procedure I W O t) :
    ∃ q : Procedure I W O t, ∀ v y E,
      q.prob v y E = (∑ z, (p z).prob v y E) / (Fintype.card Z : ℝ) := by
  let c : ℂ := (Real.sqrt (Fintype.card Z) : ℂ)⁻¹
  let K : Gate I W := fun i j => if i = j then c else 0
  have pos : 0 < (Fintype.card Z : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hc : Complex.normSq c = (Fintype.card Z : ℝ)⁻¹ := by
    unfold c
    rw [Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt pos.le]
  have hK (v : State I W) : act K v = c • v := by
    funext i
    simp [act, K, ite_mul]
  have hm (v : State I W) : ∑ _ : Z, mass (act K v) = mass v := by
    rw [sum_const, card_univ, nsmul_eq_mul, hK, mass_smul, hc,
      mul_inv_cancel_left₀ pos.ne']
  refine ⟨.step (R := Z) ⟨fun _ => K, hm⟩ p, fun v y E => ?_⟩
  rw [Procedure.prob]
  simp only [hK, Procedure.prob_smul, hc, ← mul_sum, div_eq_inv_mul]

private theorem fair_ket (r : Register I W) (y : I → Bool) (b : Bool) :
    (fair (t := t)).prob (ket r) y (· = b) = 1/2 := by
  cases b <;> simp [fair, prob_choose, Procedure.prob_halt_ket]

/-- Query one candidate. The loose budget t+1 lets the procedure
participate in a mixture with a procedure that uses more queries. -/
private def test (r : Register (Question n) W) (f : Word n → Bool) (z : Word n) :
    Procedure (Question n) W Bool (t+1) :=
  Compile.node r («prefix» z n) (fun b => if b then .halt (fun _ => f z) else fair)

private theorem test_prob (r : Register (Question n) W) (f : Word n → Bool) (x z : Word n) :
    (test (t := t) r f z).prob (ket r) (oracle x) (· = f x) =
      1/2 + if z = x then 1/2 else 0 := by
  rw [test, Compile.prob_node]
  by_cases h : z = x
  · subst z
    simp [oracle_prefix, Procedure.prob_halt_ket]
    norm_num
  · have miss := (oracle_full x z).not.mpr h
    simp [miss, h, fair_ket]

/-- For a nonempty family the probability of guessing a particular
member is the reciprocal of its cardinality. This equality also covers
the empty family, in which case the conditional term always vanishes. -/
theorem guess (ht : 0 < t) (r : Register (Question n) W) (S : Finset (Word n))
    (f : Word n → Bool) :
    ∃ p : Procedure (Question n) W Bool t, ∀ x,
      p.prob (ket r) (oracle x) (· = f x) = 1/2 +
        if x ∈ S then 1/(2*(S.card:ℝ)) else 0 := by
  cases t with
  | zero => omega
  | succ t =>
    by_cases hs : S.Nonempty
    · let _ : Nonempty S := nonempty_coe_sort.mpr hs
      obtain ⟨p, hp⟩ := uniform (fun z : S => test (t := t) r f z.val)
      refine ⟨p, fun x => ?_⟩
      have hc : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
      rw [hp]
      simp only [test_prob, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
        Fintype.card_coe]
      rw [univ_eq_attach, sum_attach S (fun z => if z = x then (1:ℝ)/2 else 0),
        sum_ite_eq']
      by_cases hx : x ∈ S <;> simp only [hx, ↓reduceIte] <;> field_simp
      ring
    · have h : S = ∅ := not_nonempty_iff_eq_empty.mp hs
      exact ⟨fair, fun x => by simp [fair_ket, h]⟩

/-- With the exceptional-family budget, the advantage on each exceptional
word is at least twice γ. On other words the output is fair. -/
theorem rare (ht : 0 < t) (ha : a ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (budget : 4*γ*(n:ℝ)*(2:ℝ)^(n-a) ≤ 1)
    (r : Register (Question n) W) (f : Word n → Bool) :
    ∃ p : Procedure (Question n) W Bool t, ∀ x,
      1/2 + (if Exceptional a x then 2*γ else 0) ≤ p.prob (ket r) (oracle x) (· = f x) := by
  let S := univ.filter (Exceptional (n := n) a)
  obtain ⟨p, hp⟩ := guess ht r S f
  refine ⟨p, fun x => ?_⟩
  have hm : x ∈ S ↔ Exceptional a x := by simp [S]
  rw [hp]
  by_cases hx : Exceptional a x
  · have pos : 0 < (S.card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x, hm.mpr hx⟩)
    rw [ite_eq_left hx, ite_eq_left (hm.mpr hx)]
    apply add_le_add_right
    rw [le_div_iff₀ (by positivity)]
    have size : (S.card:ℝ) ≤ n * (2:ℝ)^(n-a) := by
      exact_mod_cast exceptional_card ha
    linarith only [budget, mul_le_mul_of_nonneg_left size hγ.le]
  · rw [ite_eq_right hx, ite_eq_right (hm.not.mpr hx)]

end Theory.SubstringRare
end
end
