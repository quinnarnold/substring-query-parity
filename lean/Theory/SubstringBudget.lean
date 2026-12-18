module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Query budgets for small advantages

We round the query count up and the common block width down. Every
remaining bit goes into the initial prefix. This leaves at least a
third of the word in that prefix and preserves the required product
of square roots. The two estimates include the factor of two from
mixing the procedures.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringBudget

/-- Logarithm to base two. The inequalities below use positive arguments. -/
def logTwo (x : ℝ) : ℝ := Real.log x / Real.log 2

def L (n : ℕ) (γ : ℝ) : ℝ := logTwo (2 + γ * 2^n)
def R (n : ℕ) (γ : ℝ) : ℝ := n / L n γ
def u (n : ℕ) (γ : ℝ) : ℝ := logTwo (2 + R n γ)

variable {x y γ : ℝ} {n t b a : ℕ}

private theorem logTwo_le_iff (hx : 0 < x) (hy : 0 < y) :
    logTwo x ≤ logTwo y ↔ x ≤ y := by
  rw [logTwo, logTwo, div_le_div_iff_of_pos_right (Real.log_pos (by norm_num)),
    Real.log_le_log_iff hx hy]

private theorem logTwo_mono (hx : 0 < x) (h : x ≤ y) : logTwo x ≤ logTwo y :=
  (logTwo_le_iff hx (hx.trans_le h)).mpr h

private theorem logTwo_two : logTwo 2 = 1 :=
  div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

private theorem logTwo_pow (x : ℝ) (n : ℕ) :
    logTwo (x^n) = (n:ℝ) * logTwo x := by
  rw [logTwo, Real.log_pow, logTwo, mul_div_assoc]

private theorem logTwo_two_pow (n : ℕ) : logTwo (2^n) = n := by
  rw [logTwo_pow, logTwo_two, mul_one]

private theorem logTwo_mul (hx : 0 < x) (hy : 0 < y) :
    logTwo (x*y) = logTwo x + logTwo y := by
  rw [logTwo, Real.log_mul hx.ne' hy.ne', add_div]
  rfl

theorem one_le_L (hγ : 0 < γ) : 1 ≤ L n γ := by
  rw [← logTwo_two, L]
  exact logTwo_mono (by norm_num) (le_add_of_nonneg_right (by positivity))

private theorem R_nonneg (hγ : 0 < γ) : 0 ≤ R n γ :=
  div_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (one_le_L hγ))

theorem one_le_u (hγ : 0 < γ) : 1 ≤ u n γ := by
  rw [← logTwo_two, u]
  exact logTwo_mono (by norm_num) (le_add_of_nonneg_right (R_nonneg hγ))

/-- The initial guessed substring has length n minus j. The natural
ceiling of a negative number is zero, which includes tiny advantages. -/
theorem randomized (hγ : 0 < γ) (half : γ ≤ 1/2) :
    ∃ j : ℕ, j ≤ n ∧ γ*2*(2:ℝ)^(n-j) ≤ 1 ∧ 2*(j:ℝ)+3 ≤ 5*(1+L n γ) := by
  let z := γ*2*(2:ℝ)^n
  have hz : 0 < z := by unfold z; positivity
  let j := ⌈logTwo z⌉₊
  have hj : j ≤ n := by
    apply Nat.ceil_le.mpr
    rw [← logTwo_two_pow n]
    exact logTwo_mono hz (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨j, hj, ?_, ?_⟩
  · have h : z ≤ (2:ℝ)^j := by
      rw [← logTwo_le_iff hz (by positivity), logTwo_two_pow]
      exact Nat.le_ceil _
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^j)
    rw [one_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hj]
    exact h
  · have hl := one_le_L (n := n) hγ
    have h : logTwo z ≤ 1 + L n γ := by
      have bound : z ≤ 2*(2+γ*2^n) := by unfold z; linarith
      apply (logTwo_mono hz bound).trans_eq
      rw [logTwo_mul (by norm_num) (by positivity), logTwo_two, L]
    have hceil : (j:ℝ) ≤ (⌈1+L n γ⌉₊ : ℝ) := Nat.cast_le.mpr (Nat.ceil_mono h)
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 1+L n γ by linarith)]

/-- Starting at n = 16, one factor of two dominates each increase
of the fourth power. This avoids a real-variable derivative estimate. -/
private theorem fourth_le_pow (hn : 16 ≤ n) : (n:ℝ)^4 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (16:ℝ) ≤ n := by exact_mod_cast hn
    calc
      ((n+1:ℕ):ℝ)^4 ≤ ((17/16:ℝ)*n)^4 :=
        pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
      _ ≤ 2*(n:ℝ)^4 := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ ≤ 2*2^n := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (2:ℝ)^(n+1) := by rw [pow_succ, mul_comm]

private theorem logTwo_n (hn : 16 ≤ n) : logTwo n ≤ (n:ℝ)/4 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h := logTwo_mono (by positivity) (fourth_le_pow hn)
  rw [logTwo_pow, logTwo_two_pow] at h
  norm_num at h
  linarith

/-- After mixing, the exceptional routine still meets its advantage
target whenever the initial prefix has at least n/3 bits. -/
private theorem exceptional_budget (hγ : 0 < γ) (hn : 16 ≤ n)
    (long : 12 * (2 + L n γ) ≤ n) (ha : a ≤ n) (hpref : n ≤ 3*a) :
    4*γ*(n:ℝ)*(2:ℝ)^(n-a) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ha' : (n:ℝ) ≤ 3*a := by exact_mod_cast hpref
  have h : (2:ℝ)^2 * n * (2+γ*2^n) ≤ (2:ℝ)^a := by
    rw [← logTwo_le_iff (by positivity) (by positivity),
      logTwo_mul (by positivity) (by positivity), logTwo_mul (by positivity) hn',
      logTwo_two_pow, logTwo_two_pow, ← L]
    push_cast
    linarith [logTwo_n hn]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℝ)^a)
  rw [one_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel ha]
  linarith only [h, hn']

/-- The t blocks supply at least t u / 4 bits of logarithmic gain. -/
private theorem product_budget (hγ : 0 < γ) (hb : 0 < b)
    (width : 2 + R n γ ≤ (b:ℝ)^2) (steps : 8 * L n γ ≤ t * u n γ) :
    4*γ*(2:ℝ)^n ≤ (Real.sqrt b)^t := by
  have hr := R_nonneg (n := n) hγ
  have h : u n γ ≤ 2 * logTwo b := by
    have cmp := logTwo_mono (by positivity) width
    rw [logTwo_pow] at cmp
    simpa only [u, Nat.cast_ofNat] using cmp
  have total := steps.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t))
  calc
    _ ≤ (2+γ*2^n)^2 := by nlinarith [sq_nonneg (γ*2^n)]
    _ ≤ (Real.sqrt b)^t := by
      rw [← logTwo_le_iff (by positivity) (by positivity), logTwo_pow, logTwo_pow,
        ← L]
      have root : logTwo (Real.sqrt b) = logTwo b / 2 := by
        rw [logTwo, Real.log_sqrt (Nat.cast_nonneg _), logTwo]
        ring
      rw [root]
      push_cast
      linarith only [total]

/-- For R up to 2^20 the denominator u is at most 21, so twice the
word length already fits the stated budget. -/
private theorem direct_budget (hγ : 0 < γ) (hR : R n γ ≤ 2^20) :
    2*(n:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) := by
  have hl := one_le_L (n := n) hγ
  have hu := one_le_u (n := n) hγ
  have hr := R_nonneg (n := n) hγ
  have h₁ : (n:ℝ) ≤ 2^20 * L n γ := (div_le_iff₀ (by linarith : 0 < L n γ)).mp hR
  have h₂ : u n γ ≤ 21 := by
    have h := logTwo_mono (show 0 < 2 + R n γ by linarith)
      (show 2 + R n γ ≤ 2^21 by linarith)
    rw [logTwo_two_pow] at h
    norm_num at h
    exact h
  have h₃ : 0 < u n γ := by linarith
  have h₄ : 0 ≤ L n γ / u n γ := div_nonneg (by linarith) h₃.le
  have h₅ := mul_le_mul_of_nonneg_left h₂ h₄
  rw [div_mul_cancel₀ _ h₃.ne'] at h₅
  linarith only [h₁, h₄, h₅]

/-- Round up the number of queries before rounding the block width. -/
private theorem choose_steps (hγ : 0 < γ) (n : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 8*L n γ ≤ t * u n γ ∧ (t:ℝ) ≤ 9*L n γ ∧
      (t:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) := by
  have hl := one_le_L (n := n) hγ
  have hu := one_le_u (n := n) hγ
  have hl' : 0 < L n γ := by linarith
  have hu' : 0 < u n γ := by linarith
  have h : 0 < 8 * L n γ / u n γ := by positivity
  have up := Nat.ceil_lt_add_one h.le
  refine ⟨⌈8 * L n γ / u n γ⌉₊, Nat.ceil_pos.mpr h,
    (div_le_iff₀ hu').mp (Nat.le_ceil _), ?_, ?_⟩
  · linarith [div_le_self (show 0 ≤ 8 * L n γ by positivity) hu]
  · apply up.le.trans
    rw [mul_div_assoc]
    linarith [show 0 ≤ L n γ / u n γ by positivity]

/-- Use t equal blocks of width floor(2n/(3t)). All unused bits stay
in the initial prefix, including the remainder from the floor. -/
private theorem choose_blocks (ht : 0 < t) (fit : 3*t ≤ n) :
    ∃ b a : ℕ, 0 < b ∧ a+t*b = n ∧ n ≤ 3*a ∧ (n:ℝ) ≤ 3*t*b := by
  let z : ℝ := 2*n/(3*t)
  let b := ⌊z⌋₊
  have ht' : 0 < 3*(t:ℝ) := by positivity
  have fit' : 3*(t:ℝ) ≤ n := by exact_mod_cast fit
  have lo : (b:ℝ) ≤ 2*n/(3*(t:ℝ)) := Nat.floor_le (by positivity)
  have hi : 2*n/(3*(t:ℝ)) < b + 1 := Nat.lt_floor_add_one z
  rw [le_div_iff₀ ht'] at lo
  rw [div_lt_iff₀ ht'] at hi
  have h₁ : 3*(t*b) ≤ 2*n := by
    have h : 3*((t:ℝ)*b) ≤ 2*n := by linarith
    exact_mod_cast h
  have h₂ : (n:ℝ) ≤ 3*t*b := by linarith
  have h₃ : 0 < b := by
    by_contra! h
    have h' : b = 0 := by omega
    rw [h', Nat.cast_zero, mul_zero] at h₂
    linarith
  exact ⟨b, n - t*b, h₃, by omega, by omega, h₂⟩

/-- In the large-ratio regime the width squared dominates 2+R. -/
private theorem block_width (hγ : 0 < γ) (hR : 2^20 ≤ R n γ)
    (ht : (t:ℝ) ≤ 9*L n γ) (wide : (n:ℝ) ≤ 3*t*b) :
    2 + R n γ ≤ (b:ℝ)^2 := by
  have hl := one_le_L (n := n) hγ
  have h : R n γ ≤ 27*b := by
    apply (div_le_iff₀ (by linarith : 0 < L n γ)).mpr
    linarith only [wide, mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg b)]
  have hpos := R_nonneg (n := n) hγ
  have low : 729 * (2 + R n γ) ≤ (R n γ)^2 := by
    linarith [mul_le_mul_of_nonneg_right hR hpos, sq (R n γ)]
  linarith [pow_le_pow_left₀ hpos h 2]

/-- Either exact reconstruction fits, or the same t, b and a satisfy
both advantage constraints and the query bound. The arithmetic in this
alternative uses only positivity of the requested advantage. -/
theorem quantum (hγ : 0 < γ) (_half : γ ≤ 1/2) :
    2*(n:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) ∨
    ∃ t b a : ℕ, 0 < t ∧ 0 < b ∧ a+t*b = n ∧
      4*γ*(2:ℝ)^n ≤ (Real.sqrt b)^t ∧
      4*γ*(n:ℝ)*(2:ℝ)^(n-a) ≤ 1 ∧
      (t:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) := by
  rcases le_total (R n γ) (2^20) with hR | hR
  · exact .inl (direct_budget hγ hR)
  right
  have hl := one_le_L (n := n) hγ
  have long : 2^20 * L n γ ≤ n := (le_div_iff₀ (by linarith : 0 < L n γ)).mp hR
  have hn : 16 ≤ n := by
    exact_mod_cast (show (16:ℝ) ≤ n by linarith)
  obtain ⟨t, ht, steps, upper, cost⟩ := choose_steps hγ n
  have fit : 3*t ≤ n := by
    exact_mod_cast (show 3*(t:ℝ) ≤ n by linarith)
  obtain ⟨b, a, hb, parts, hpref, wide⟩ := choose_blocks ht fit
  exact ⟨t, b, a, ht, hb, parts, product_budget hγ hb (block_width hγ hR upper wide) steps,
    exceptional_budget hγ hn (by linarith) (by omega) hpref, cost⟩

end Theory.SubstringBudget
end
