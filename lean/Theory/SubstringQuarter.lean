module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite rate calculation for the permutation switches

The estimate uses the squared coefficient bound. All logarithms
in this module are natural. The exponential series gives the factorial lower
bound. For the profiles, use the term of degree v in (1+x)^(H+v) with
x = τ/128, so v ≤ x² n makes both logarithmic costs linear in x n.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringQuarter

open Finset Real

private theorem half_log_two : (1/2 : ℝ) ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
  rw [log_inv] at h
  linarith

private theorem factorial_lower {q : ℕ} (hq : 0 < q) :
    (q:ℝ)*log q - q ≤ log q.factorial := by
  have hp : 0 < (q.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos q)
  have e := log_le_log (by positivity)
    (Real.pow_div_factorial_le_exp q (Nat.cast_nonneg q) q)
  rw [log_div (by positivity) hp.ne',log_pow,log_exp] at e
  linarith

private theorem factorial_upper (M : ℕ) : log M.factorial ≤ (M:ℝ)*log M := by
  have h : (M.factorial:ℝ) ≤ (M:ℝ)^M := by exact_mod_cast Nat.factorial_le_pow M
  exact (log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos M)) h).trans_eq (log_pow _ _)

private theorem profile {x : ℝ} {H v n : ℕ} (hx : 0 < x) (small : x ≤ 1)
    (size : H ≤ 3*n) (few : (v:ℝ) ≤ x^2*n) :
    log ((H+v).choose v) ≤ 5*x*n := by
  have pick : x^v * ((H+v).choose v : ℝ) ≤ (x+1)^(H+v) := by
    rw [add_pow]
    have h := single_le_sum (s := range (H+v+1))
      (f := fun i => x^i * 1^(H+v-i) * ((H+v).choose i : ℝ))
      (fun i _ => by positivity) (a := v) (mem_range.mpr (by omega))
    simpa only [one_pow,mul_one] using h
  have pos : 0 < ((H+v).choose v : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have part := log_le_log (by positivity) pick
  rw [log_mul (by positivity) pos.ne',log_pow,log_pow,Nat.cast_add] at part
  have left : ((H:ℝ)+v)*log (x+1) ≤ (4*n)*x := by
    have h : (H:ℝ) ≤ 3*n := by exact_mod_cast size
    have vn : (v:ℝ) ≤ n := by
      have sq : x^2 ≤ 1 := by nlinarith
      exact few.trans (mul_le_of_le_one_left (Nat.cast_nonneg n) sq)
    have l : log (x+1) ≤ x := by
      linarith only [log_le_sub_one_of_pos (by positivity : 0 < x+1)]
    exact (mul_le_mul_of_nonneg_left l (by positivity)).trans
      (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have right : (v:ℝ) * (-log x) ≤ x*n := by
    have inv : -log x ≤ 1/x := by
      rw [one_div,← log_inv]
      exact (log_le_sub_one_of_pos (inv_pos.mpr hx)).trans (sub_le_self _ zero_le_one)
    calc
      _ ≤ (v:ℝ)*(1/x) := mul_le_mul_of_nonneg_left inv (Nat.cast_nonneg v)
      _ = (v:ℝ)/x := by rw [← mul_div_assoc,mul_one]
      _ ≤ _ := (div_le_iff₀ hx).mpr (few.trans_eq (by ring))
  calc
    _ ≤ ((H:ℝ)+v)*log (x+1) + (v:ℝ)*(-log x) := by linarith only [part]
    _ ≤ (4*n)*x + x*n := add_le_add left right
    _ = _ := by ring

private theorem interpolation {d J v : ℕ} (hJ : 1 ≤ J) (hv : v = d*J*(3*2)) :
    2*((d:ℝ)*log (32*(2+2^J))) ≤ 3*(v:ℝ)*log 2 := by
  have coeff : (32*(2+2^J) : ℝ) ≤ 2^(J+7) := by
    rw [pow_add]
    have h : (1:ℝ) ≤ 2^J := one_le_pow₀ (by norm_num)
    linarith
  have lc := log_le_log (by positivity) coeff
  rw [log_pow,Nat.cast_add,Nat.cast_ofNat] at lc
  have scale : 2*(d:ℝ)*(J+7) ≤ 3*(v:ℝ) := by
    have one : (1:ℝ) ≤ J := by exact_mod_cast hJ
    rw [hv]
    push_cast
    have nn : (0:ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith only [mul_le_mul_of_nonneg_left one nn,nn]
  calc
    _ ≤ 2*((d:ℝ)*((J+7)*log 2)) := by gcongr
    _ = (2*(d:ℝ)*(J+7))*log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right scale (log_nonneg (by norm_num))

private theorem upper {τ : ℝ} {M H v n d J : ℕ} (ht : 0 < τ) (top : τ < 1)
    (hJ : 1 ≤ J) (hv : v = d*J*(3*2)) (size : H ≤ 3*n)
    (cost : (M:ℝ)*log M ≤ τ*n/16*log 2) (few : (v:ℝ) ≤ (τ/128)^2*n) :
    log M.factorial + log ((H+v).choose v) + 2*((d:ℝ)*log (32*(2+2^J))) ≤
      21*(τ/128)*n*log 2 := by
  let x := τ/128
  have hx : 0 < x := by unfold x; positivity
  have small : x ≤ 1 := by unfold x; linarith
  have m : log M.factorial ≤ 8*x*n*log 2 :=
    (factorial_upper M).trans (cost.trans_eq (by unfold x; ring))
  have p : log ((H+v).choose v) ≤ 10*x*n*log 2 := by
    apply (profile hx small size few).trans
    exact (show 5*x*n = 10*x*n*(1/2) by ring).le.trans
      (mul_le_mul_of_nonneg_left half_log_two (by positivity))
  have c : 2*((d:ℝ)*log (32*(2+2^J))) ≤ 3*x*n*log 2 := by
    have vv : (v:ℝ) ≤ x*n := few.trans
      (mul_le_mul_of_nonneg_right (by nlinarith : x^2 ≤ x) (Nat.cast_nonneg n))
    apply (interpolation hJ hv).trans
    rw [mul_assoc 3 x]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left vv (by norm_num))
      (log_nonneg (by norm_num))
  change _ ≤ 21*x*n*log 2
  linarith only [m,p,c]

private theorem switch {q h : ℕ} {τ : ℝ} (ht : 0 < τ) (hh : 8/τ ≤ (h:ℝ))
    (hq : q = 2^h) :
    (q:ℝ)*h*log 2*(1-τ/2) ≤ 2*log q.factorial - q*log q := by
  have four : (4:ℝ) ≤ h*τ*log 2 := by
    calc
      _ = 8*(1/2:ℝ) := by norm_num
      _ ≤ _ := mul_le_mul ((div_le_iff₀ ht).mp hh) half_log_two (by norm_num) (by positivity)
  have eq : log q = (h:ℝ)*log 2 := by rw [hq,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  have fact := factorial_lower (show 0 < q by rw [hq]; positivity)
  rw [eq] at fact ⊢
  nlinarith only [fact,mul_le_mul_of_nonneg_left four (Nat.cast_nonneg q)]

private theorem lower {a τ γ : ℝ} {h q S n : ℕ} (ha : 0 < a)
    (eq : τ = 1-4*a) (ht : 0 < τ) (hh : 8/τ ≤ (h:ℝ)) (hq : q = 2^h)
    (bias : (2:ℝ)^(-a*n) ≤ γ) (size : (n:ℝ) ≤ 2*q*h*S*(1+τ/16)) :
    3*τ/16*n*log 2 ≤ log 4 + 2*log γ + 2*(S*log q.factorial) - S*(q*log q) := by
  have lg := log_le_log (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _) bias
  rw [log_rpow (by norm_num)] at lg
  have loss : 2*(2*a+3*τ/16)*(1+τ/16) ≤ 1-τ/2 := by
    rw [show a = (1-τ)/4 by linarith only [eq]]
    nlinarith only [ht,sq_nonneg τ]
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have main : (2*a+3*τ/16)*n*log 2 ≤ (S:ℝ)*(2*log q.factorial - q*log q) := by
    calc
      _ ≤ (2*a+3*τ/16)*(2*q*h*S*(1+τ/16))*log 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size (by positivity)) l2.le
      _ = (S:ℝ)*((q:ℝ)*h*log 2*(2*(2*a+3*τ/16)*(1+τ/16))) := by ring
      _ ≤ (S:ℝ)*((q:ℝ)*h*log 2*(1-τ/2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left loss (by positivity)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (switch ht hh hq) (Nat.cast_nonneg S)
  nlinarith only [main,lg,log_nonneg (by norm_num : 1 ≤ (4:ℝ))]

private theorem take_logs {q S M H v J d : ℕ} {γ : ℝ} (hp : 0 < q) (hg : 0 < γ)
    (bound : 4*γ^2*((q.factorial:ℝ)^S)^2 ≤ ((q:ℝ)^q)^S * (M.factorial:ℝ) *
      ((H+v).choose v : ℝ) * ((32*(2+2^J) : ℝ)^d)^2) :
    log 4 + 2*log γ + 2*(S*log q.factorial) - S*(q*log q) ≤
      log M.factorial + log ((H+v).choose v) + 2*((d:ℝ)*log (32*(2+2^J))) := by
  have qp : 0 < (q.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have mp : 0 < (M.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have cp : 0 < ((H+v).choose v : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have raw := log_le_log (by positivity) bound
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity)] at raw
  simp only [log_pow,Nat.cast_ofNat] at raw
  linarith only [raw]

/-- With the stated finite length and entropy bounds, the squared
inequality forces degree strictly above the stated linear rate. -/
theorem rate {a γ τ : ℝ} {h q S M H n J d : ℕ}
    (ha : 0 < a) (quarter : a < 1/4) (eq : τ = 1-4*a)
    (hh : 8/τ ≤ (h:ℝ)) (hq : q = 2^h) (hJ : J = 3*q^2)
    (hn : 1 ≤ n) (_hd : 1 ≤ d) (hH : H ≤ 3*n)
    (bias : (2:ℝ)^(-a*n) ≤ γ) (size : (n:ℝ) ≤ 2*q*h*S*(1+τ/16))
    (cost : (M:ℝ)*log M ≤ τ*n/16*log 2)
    (bound : 4*γ^2*((q.factorial:ℝ)^S)^2 ≤ ((q:ℝ)^q)^S * (M.factorial:ℝ) *
      ((H+d*J*(3*2)).choose (d*J*(3*2)) : ℝ) * ((32*(2+2^J) : ℝ)^d)^2) :
    τ^2*n/(6*J*128^2) < (d:ℝ) := by
  have ht : 0 < τ := by linarith only [eq,quarter]
  have top : τ < 1 := by linarith only [eq,ha]
  have hp : 0 < q := by rw [hq]; positivity
  have jp : 0 < J := by rw [hJ]; positivity
  have hg : 0 < γ := (Real.rpow_pos_of_pos (by norm_num) _).trans_le bias
  by_contra! small
  have few : ((d*J*(3*2) : ℕ):ℝ) ≤ (τ/128)^2*n := by
    have h := (le_div_iff₀ (by positivity)).mp small
    push_cast
    linarith only [h]
  have l := lower ha eq ht hh hq bias size
  have r := upper ht top jp rfl hH cost few
  have comp := (l.trans (take_logs hp hg bound)).trans r
  have l2 : 0 < log 2 := log_pos (by norm_num)
  have positive : 0 < τ*n*log 2 := by positivity
  linarith only [positive,comp]

end Theory.SubstringQuarter
end
end
