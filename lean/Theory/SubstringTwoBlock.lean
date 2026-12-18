module
public import Theory.SubstringTwoHaar
public import Theory.SubstringTransfer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A single phase query for a family of intervals

Distribute each candidate amplitude uniformly over b² intervals and prepare
the minus state in the answer register. After the query, take the minus
component and sum the negated projections for the two endpoints. On a
candidate accepted at every interval with all three endpoint variants
rejected, each interval contributes half its incoming share.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTwoBlock

open Finset Theory.SubstringPrefix Theory.SubstringParity Theory.SubstringTransfer
  Theory.SubstringTwoHaar

variable {n b : ℕ}

abbrev X (n : ℕ) := Fin n → Bool
abbrev A (b : ℕ) := Fin b × Fin b
abbrev J (n b : ℕ) := X n × A b

/-! ## Preparing and reading the minus state -/

private theorem card_A (b : ℕ) : (Fintype.card (A b) : ℝ) = (b : ℝ)^2 := by
  simp [A, sq]

private def minusAmp : ℝ := (Real.sqrt 2)⁻¹

private theorem minusAmp_sq : minusAmp^2 = 1 / 2 := by
  simp [minusAmp, inv_pow, Real.sq_sqrt]

private def phase (t : Bool) : ℝ := if t then -minusAmp else minusAmp

private def pre (n b : ℕ) (q : J n b × Bool) (x : X n) : ℝ :=
  if q.1.1 = x then phase q.2 / b else 0

private theorem pre_apply (w : X n → ℝ) (x : X n) (a : A b) (t : Bool) :
    applyR (pre n b) w ((x,a),t) = (phase t / b) * w x := by
  simp [applyR, pre, ite_mul]

/-- The b² labels compensate for the factor 1/b in each amplitude. -/
private theorem pre_isometry (hb : 0 < b) (w : X n → ℝ) :
    weight (applyR (pre n b) w) = weight w := by
  rw [weight, Fintype.sum_prod_type, Fintype.sum_prod_type, weight]
  apply sum_congr rfl
  intro x _
  simp only [Fintype.sum_bool, pre_apply, phase, ite_true, Bool.false_eq_true, ite_false,
    mul_pow, div_pow, neg_sq, minusAmp_sq, sum_const, card_univ, nsmul_eq_mul, card_A]
  have nb : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  field_simp
  ring

private def readPhase (v : J n b × Bool → ℝ) (a : A b) (x : X n) : ℝ :=
  minusAmp * (v ((x,a),false) - v ((x,a),true))

private theorem read_le (v : J n b × Bool → ℝ) (a : A b) (x : X n) :
    readPhase v a x ^ 2 ≤ v ((x,a),true)^2 + v ((x,a),false)^2 := by
  rw [readPhase, mul_pow, minusAmp_sq]
  nlinarith [sq_nonneg (v ((x,a),false) + v ((x,a),true))]

private theorem read_answer (label : X n → A b → Question n) (y : Question n → Bool)
    (w : X n → ℝ) (a : A b) :
    readPhase (answer (Function.uncurry label) y (applyR (pre n b) w)) a =
      fun x => (w x / b) * (if y (label x a) then -1 else 1) := by
  funext x
  cases ht : y (label x a) <;>
    simp [readPhase, answer, ht, pre_apply, phase] <;>
    ring_nf <;> rw [minusAmp_sq] <;> ring

/-! ## Recombining the interval projections -/

/-- Sum the negative projections of the minus components. -/
private def post (l r : A b → Fin n) (x : X n) (q : J n b × Bool) : ℝ :=
  -K (l q.1.2) (r q.1.2) x q.1.1 * phase q.2

private theorem post_apply (l r : A b → Fin n) (v : J n b × Bool → ℝ) (x : X n) :
    applyR (post l r) v x = -(∑ a, P (l a) (r a) (readPhase v a) x) := by
  rw [applyR, Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
  simp only [← matrix, Fintype.sum_bool, ← sum_neg_distrib]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro z _
  simp [post, phase, readPhase]
  ring

/-- Both the projection sum and the minus component contract on arbitrary inputs. -/
private theorem post_contracts (l r : A b → Fin n) (hle : ∀ a, l a < r a)
    (inj : Function.Injective (fun a => (l a, r a))) : Contracts (post l r) := by
  intro v
  rw [weight, weight, Fintype.sum_prod_type, Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm]
  simp only [post_apply, neg_sq, Fintype.sum_bool]
  apply (contract l r hle inj (readPhase v)).trans
  exact sum_le_sum fun a _ => sum_le_sum fun x _ => read_le v a x

/-- Only the first of the four endpoint choices carries a negative phase. -/
private theorem one_interval (b : ℕ) {i j : Fin n} (hij : i < j)
    (w : X n → ℝ) (p : X n → Bool)
    (hw : ∀ x z : X n, (∀ k, i < k → k < j → x k = z k) → w x = w z)
    (hp : ∀ x z : X n, (∀ k, i ≤ k → k ≤ j → x k = z k) → p x = p z)
    (x : X n) (hx : p x = true ∧ p (flipBit i x) = false ∧
      p (flipBit j x) = false ∧ p (flipBit i (flipBit j x)) = false) :
    -P i j (fun z => (w z / b) * (if p z then -1 else 1)) x = w x / b / 2 := by
  have left (z : X n) : w (flipBit i z) = w z := by
    apply hw
    intro k hi _
    simp [flipBit, hi.ne']
  have right : w (flipBit j x) = w x := by
    apply hw
    intro k _ hj
    simp [flipBit, hj.ne]
  rw [action i j hij]
  · obtain ⟨h, hl, hr, hlr⟩ := hx
    simp [h, hl, hr, hlr, left, right]
    ring
  · intro u z he
    rw [hp u z he, hw u z (fun k hi hj => he k hi.le hj.le)]

/-- One bit query over b² distinct intervals. If the input depends only
on the interior of each interval, the output depends only on their union.
Where all labels succeed and all three endpoint variants fail, the
amplitude is multiplied by b/2. -/
theorem step (l r : A b → Fin n) (hb : 0 < b) (hle : ∀ a, l a < r a)
    (inj : Function.Injective (fun a => (l a, r a))) (label : X n → A b → Question n)
    (hlab : ∀ (x z : X n) a, (∀ k, l a ≤ k → k ≤ r a → x k = z k) →
      label x a = label z a) :
    ∃ s : Step (Question n) (X n) (J n b), ∀ (y : Question n → Bool) (w : X n → ℝ),
      (∀ (x z : X n) a, (∀ k, l a < k → k < r a → x k = z k) → w x = w z) →
      (∀ x z : X n, (∀ a k, l a ≤ k → k ≤ r a → x k = z k) →
        s.run y w x = s.run y w z) ∧
      (∀ x : X n, (∀ a, y (label x a) = true ∧
          y (label (flipBit (l a) x) a) = false ∧
          y (label (flipBit (r a) x) a) = false ∧
          y (label (flipBit (l a) (flipBit (r a) x)) a) = false) →
        s.run y w x = w x * (b : ℝ) / 2) := by
  let s : Step (Question n) (X n) (J n b) :=
    ⟨Function.uncurry label, pre n b, post l r, fun w => (pre_isometry hb w).le,
      post_contracts l r hle inj⟩
  refine ⟨s, fun y w hw => ?_⟩
  have eval (x : X n) : s.run y w x = -(∑ a, P (l a) (r a)
      (fun z => (w z / b) * (if y (label z a) then -1 else 1)) x) := by
    simp only [s, Step.run, post_apply, read_answer]
  constructor
  · intro x z h
    rw [eval, eval]
    exact congrArg Neg.neg (sum_congr rfl fun a _ => through _ _ _ x z (h a))
  · intro x hx
    calc
      _ = ∑ _a : A b, w x / b / 2 := by
        rw [eval, ← sum_neg_distrib]
        exact sum_congr rfl fun a _ =>
          one_interval b (hle a) w (fun z => y (label z a)) (fun u z => hw u z a)
            (fun u z h => congrArg y (hlab u z a h)) x (hx a)
      _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, card_A]
        have nb : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
        field_simp

end Theory.SubstringTwoBlock
end
end
