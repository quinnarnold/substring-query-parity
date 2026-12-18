module
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the width of the two-endpoint queries

When the requested probability is larger than a uniform guess can
supply, use the integer part of n/(8t) positions per end and round.
The gain on ordinary words and the cost of guessing an exceptional
word both allow an equal mixture of the two procedures.
-/

@[expose] public section
namespace Theory.SubstringTwoSize

variable {n t b : ℕ} {p : ℝ}

/-- A factor n fits in the unused exponent whenever m ≤ n/2. -/
private theorem room {m : ℕ} (h : 2*m ≤ n) : (n:ℝ) * (2:ℝ)^m ≤ (2:ℝ)^n := by
  have grow (k : ℕ) : 2*k ≤ 2^k := by
    cases k with
    | zero => norm_num
    | succ k =>
      have hk : k < 2^k := Nat.lt_two_pow_self
      rw [pow_succ]
      omega
  have bound : n ≤ 2^(n-m) := le_trans (by omega : n ≤ 2*(n-m)) (grow _)
  have cast : (n:ℝ) ≤ (2:ℝ)^(n-m) := by exact_mod_cast bound
  apply (mul_le_mul_of_nonneg_right cast (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
  rw [← pow_add, Nat.sub_add_cancel (by omega : m ≤ n)]

/-- Rounding down leaves b/2 at least twice the target base. -/
private theorem gain (ht : 0 < t) (wide : n ≤ 16*(t*b))
    (hyp : p*(2:ℝ)^n = ((n:ℝ)/(64*t))^(2*t)) :
    2*p*(2:ℝ)^n ≤ ((b:ℝ)/2)^(2*t) := by
  have wide' : (n:ℝ) ≤ 16*((t:ℝ)*b) := by exact_mod_cast wide
  have base : (n:ℝ)/(64*t) ≤ (b:ℝ)/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [wide']
  rw [mul_assoc, hyp]
  calc
    _ ≤ (2:ℝ)^(2*t) * ((n:ℝ)/(64*t))^(2*t) :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) (by omega)) (by positivity)
    _ = (2*((n:ℝ)/(64*t)))^(2*t) := (mul_pow _ _ _).symm
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith only [base]) _

/-- The same probability permits guessing among at most n·2^(2tb)
exceptional words, even after halving the success probability. -/
private theorem rare (fit : 8*(t*b) ≤ n) (h : 2*p*(2:ℝ)^n ≤ ((b:ℝ)/2)^(2*t)) :
    2*p*(n:ℝ)*(2:ℝ)^(2*(t*b)) ≤ 1 := by
  have hb : (b:ℝ) < (2:ℝ)^b := by exact_mod_cast (Nat.lt_two_pow_self : b < 2^b)
  have bound : 2*p*(2:ℝ)^n ≤ (2:ℝ)^(2*(t*b)) := by
    apply h.trans
    rw [show 2*(t*b) = b*(2*t) by ring, pow_mul (2:ℝ) b (2*t)]
    exact pow_le_pow_left₀ (by positivity) ((half_le_self (Nat.cast_nonneg b)).trans hb.le) _
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^n)
  rw [one_mul]
  calc
    _ = (n:ℝ)*(2*p*(2:ℝ)^n)*(2:ℝ)^(2*(t*b)) := by ring
    _ ≤ (n:ℝ)*(2:ℝ)^(2*(t*b))*(2:ℝ)^(2*(t*b)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg _))
        (by positivity)
    _ ≤ _ := by
      rw [mul_assoc, ← pow_add]
      exact room (by omega)

/-- Either a uniform guess suffices, or a positive width satisfies
both probability bounds and leaves a nonempty central interval. -/
theorem size {n t : ℕ} {p : ℝ} (ht : 0 < t)
    (hyp : p*(2:ℝ)^n = ((n:ℝ)/(64*t))^(2*t)) :
    p*(2:ℝ)^n ≤ 1 ∨ ∃ b : ℕ, 0 < b ∧ 2*(t*b) < n ∧
      2*p*(2:ℝ)^n ≤ ((b:ℝ)/2)^(2*t) ∧ 2*p*(n:ℝ)*(2:ℝ)^(2*(t*b)) ≤ 1 := by
  by_cases small : n < 16*t
  · left
    rw [hyp]
    apply pow_le_one₀ (by positivity)
    apply (div_le_one (by positivity)).mpr
    exact_mod_cast (by omega : n ≤ 64*t)
  let b := n/(8*t)
  have hb : 0 < b := Nat.div_pos (by omega) (by omega)
  have rem := Nat.mod_lt n (by omega : 0 < 8*t)
  have div : n%(8*t) + 8*t*b = n := Nat.mod_add_div n (8*t)
  rw [Nat.mul_assoc] at div
  have fit : 8*(t*b) ≤ n := by omega
  have wide : n ≤ 16*(t*b) := by omega
  have h := gain ht wide hyp
  exact Or.inr ⟨b, hb, by omega, h, rare fit h⟩

end Theory.SubstringTwoSize
end
