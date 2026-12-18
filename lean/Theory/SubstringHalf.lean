module
public import Theory.SubstringQuarter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rate with the linear coefficient estimate

Apply the squared estimate with exponent a/2. Its parameter 1−4(a/2)
is exactly 1−2a. Its switch lower bound applies here because
2 log(q!) − q log q ≤ log(q!). We make this comparison before taking
logs, using q! ≤ q^q and paying a factor two from the second copy of
the coefficient bound. This retains the same 24 versus 21 comparison
in units of (τ/128)n log 2.
-/

@[expose] public section
namespace Theory.SubstringHalf

open Real

/-- The unsquared finite inequality suffices for every exponent below
one half, with the same profile and length requirements at fixed τ. -/
theorem rate {a γ τ : ℝ} {h q S M H n J d : ℕ}
    (ha : 0 < a) (half : a < 1/2) (eq : τ = 1-2*a)
    (hh : 8/τ ≤ (h:ℝ)) (hq : q = 2^h) (hJ : J = 3*q^2)
    (hn : 1 ≤ n) (hd : 1 ≤ d) (hH : H ≤ 3*n)
    (bias : (2:ℝ)^(-a*n) ≤ γ) (size : (n:ℝ) ≤ 2*q*h*S*(1+τ/16))
    (cost : (M:ℝ)*log M ≤ τ*n/16*log 2)
    (bound : 2*γ*((q.factorial:ℝ)^S) ≤ (M.factorial:ℝ) *
      ((H+d*J*(3*2)).choose (d*J*(3*2)) : ℝ) * (32*(2+2^J) : ℝ)^d) :
    τ^2*n/(6*J*128^2) < (d:ℝ) := by
  let y := (2:ℝ)^(-(a/2)*n)
  have small : y^2 ≤ γ := by
    unfold y
    rw [sq,← Real.rpow_add (by norm_num),show -(a/2)*n + -(a/2)*n = -a*n by ring]
    exact bias
  let F := (q.factorial:ℝ)^S
  let C := (32*(2+2^J) : ℝ)^d
  have spare : 2*F ≤ ((q:ℝ)^q)^S * C := by
    have fact : (q.factorial:ℝ) ≤ (q:ℝ)^q := by exact_mod_cast Nat.factorial_le_pow q
    have two : (2:ℝ) ≤ 32*(2+2^J) := by linarith [show (0:ℝ) ≤ 2^J by positivity]
    have room : 2 ≤ C := two.trans (le_self_pow₀ (by linarith) (Nat.ne_of_gt hd))
    rw [mul_comm 2 F]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) fact S) room (by norm_num) (by positivity)
  apply SubstringQuarter.rate (a := a/2) (γ := y) (by positivity) (by linarith)
    (by linarith) hh hq hJ hn hd hH le_rfl size cost
  have compare := (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left small (by norm_num : (0:ℝ) ≤ 2))
    (show 0 ≤ F by unfold F; positivity)).trans bound
  calc
    _ = (2*y^2*F) * (2*F) := by unfold F; ring
    _ ≤ _ := mul_le_mul compare spare (by unfold F; positivity) (by positivity)
    _ = _ := by unfold C; ring

end Theory.SubstringHalf
