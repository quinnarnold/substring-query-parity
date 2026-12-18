module
public import Theory.SubstringSpan
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Costs of conditioning and counting endpoint multisets

Use a dyadic scale s between n/t and twice that ratio. At this scale
conditioning on the repeated words costs only a constant number of
bits per query. The two endpoints of each active word contribute the
factor s^(2t). A short word has a larger alphabet but only one entry,
so it fits the same budget.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringCensus

open Finset Real

variable {n t s m r L : ℕ}

/-- A convenient integral form of the binomial estimate. -/
private theorem binom {N a b : ℕ} (d : ℕ) (hb : 0 < b) (cap : N ≤ a*b) :
    N.choose d ≤ 2^(2*a) * b^d := by
  by_cases hd : N < d
  · simp [Nat.choose_eq_zero_of_lt hd]
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have scale : (N:ℝ) * (b:ℝ)⁻¹ ≤ a := by
    rw [← div_eq_mul_inv, div_le_iff₀ bp]
    exact_mod_cast cap
  have logTwo : (1:ℝ) ≤ 2 * log 2 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at h
    linarith
  have expBound : ((b:ℝ)⁻¹ + 1)^N ≤ (2:ℝ)^(2*a) := by
    apply pow_le_pow_left₀ (by positivity) (add_one_le_exp (b:ℝ)⁻¹) N |>.trans
    rw [← exp_nat_mul, ← exp_log (by positivity : (0:ℝ) < 2^(2*a)), log_pow,
      exp_le_exp]
    push_cast
    exact scale.trans (by nlinarith only [mul_le_mul_of_nonneg_left logTwo (Nat.cast_nonneg a)])
  have pick : ((b:ℝ)⁻¹)^d * (N.choose d : ℝ) ≤ ((b:ℝ)⁻¹+1)^N := by
    rw [add_pow]
    have h := single_le_sum (s := range (N+1))
      (f := fun i => ((b:ℝ)⁻¹)^i * 1^(N-i) * (N.choose i : ℝ))
      (fun i _ => by positivity) (a := d) (mem_range.mpr (by omega))
    simpa only [one_pow,mul_one] using h
  rw [inv_pow, mul_comm, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at pick
  exact_mod_cast pick.trans (mul_le_mul_of_nonneg_right expBound (by positivity))

/-- Dyadic scales for the word length and the number of bits per query. -/
theorem parameters (ht : 1 ≤ t) (hn : t ≤ n) :
    ∃ m r : ℕ, n ≤ 2^m ∧ 2^m ≤ 2*n ∧ n ≤ t*2^r ∧ t*2^r ≤ 2*n := by
  let m := (Nat.log 2 n).succ
  have hm : n ≤ 2^m := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have hm' : 2^m ≤ 2*n := by
    rw [show m = Nat.log 2 n + 1 from rfl, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))
  have ex : ∃ i : ℕ, n ≤ t * 2^i :=
    ⟨m,hm.trans (Nat.le_mul_of_pos_left _ ht)⟩
  refine ⟨m, Nat.find ex, hm, hm', Nat.find_spec ex, ?_⟩
  match eq : Nat.find ex with
  | 0 => simp; omega
  | i+1 =>
    have h : ¬ n ≤ t * 2^i := Nat.find_min ex (by omega : i < Nat.find ex)
    rw [pow_succ, ← Nat.mul_assoc]
    omega

theorem length_bounds (hm : n ≤ 2^m) (hm' : 2^m ≤ 2*n) :
    4*n*(2^r)^2 ≤ 2^(m+2*r+2) ∧ 2^(m+2*r+2) ≤ 8*n*(2^r)^2 := by
  have eq : 2^(m+2*r+2) = 4*2^m*(2^r)^2 := by
    rw [add_comm (m+2*r) 2, pow_add, pow_add, mul_comm 2 r, pow_mul]
    ring
  rw [eq]
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  · exact Nat.mul_le_mul_right _ (by omega)

/-- Bits spent identifying the dictionary of repeated substrings. -/
theorem dictionaries (hs : 0 < s) (fit : n ≤ t*s) (upper : 2^L ≤ 8*n*s^2) :
    (2^L + t/s).choose (t/s) * 4^(t/s) ≤ 2^(23*t) := by
  let k := t/s
  have hk : k ≤ t := Nat.div_le_self t s
  have sk : s*k ≤ t := Nat.mul_div_le t s
  have cap : 2^L + k ≤ 9*t*s^3 := by
    have h₁ := Nat.mul_le_mul_right (s^2) (Nat.mul_le_mul_left 8 fit)
    have h₂ : t ≤ t*s^3 := Nat.le_mul_of_pos_right _ (by positivity)
    nlinarith only [upper,hk,h₁,h₂]
  have pick := binom k (by positivity : 0 < s^3) cap
  have sh : (s^3)^k ≤ 2^(3*t) := by
    have hd : s ≤ 2^s := Nat.lt_two_pow_self.le
    apply (Nat.pow_le_pow_left (Nat.pow_le_pow_left hd 3) k).trans
    rw [← pow_mul,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by nlinarith only [sk])
  calc
    _ ≤ 2^(2*(9*t)) * 2^(3*t) * 4^t :=
      Nat.mul_le_mul (pick.trans (Nat.mul_le_mul_left _ sh))
        (Nat.pow_le_pow_right (by decide) hk)
    _ = _ := by
      rw [show (4:ℕ) = 2^2 by decide,←pow_mul,←pow_add,←pow_add]
      congr 1
      omega

/-- Each short vector occupies one slot in a larger alphabet. The
remaining queries each use two slots in the endpoint alphabet. -/
theorem profiles (hs : 0 < s) (fit : n ≤ t*s) :
    SubstringSpan.budget (6*n*s) (2*(n+1)) t ≤ 2^(27*t) * s^(2*t) := by
  by_cases z : t = 0
  · simp [SubstringSpan.budget,z]
  have ts : t ≤ t*s := Nat.le_mul_of_pos_right _ hs
  have ts₂ : t ≤ t*s^2 := Nat.le_mul_of_pos_right _ (by positivity)
  have term (j : ℕ) (hj : j ∈ range (t+1)) :
      (6*n*s+j).choose j * (2*(n+1)+2*(t-j)).choose (2*(t-j)) ≤
        2^(26*t)*s^(2*t) := by
    have le : j ≤ t := Nat.le_of_lt_succ (mem_range.mp hj)
    have cap₁ : 6*n*s+j ≤ 7*t*s^2 := by
      nlinarith only [le,ts₂,Nat.mul_le_mul_right s fit]
    have cap₂ : 2*(n+1)+2*(t-j) ≤ 6*t*s := by rw [Nat.mul_assoc 6 t s]; omega
    apply (Nat.mul_le_mul (binom j (by positivity) cap₁)
        (binom (2*(t-j)) hs cap₂)).trans
    rw [mul_mul_mul_comm,←pow_add,←pow_mul,←pow_add,
      show 2*(7*t)+2*(6*t)=26*t by omega,
      show 2*j+2*(t-j)=2*t by omega]
  apply (sum_le_sum term).trans
  rw [sum_const,card_range,smul_eq_mul]
  apply (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self : t < 2^t)).trans
  rw [← mul_assoc,← pow_add, show t + 26*t = 27*t by omega]

end Theory.SubstringCensus
end
end
