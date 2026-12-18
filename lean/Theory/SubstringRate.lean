module
public import Theory.SubstringCrux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Explicit degree constants for the finite path and interval bound. -/
@[expose] public section
noncomputable section
namespace Theory.SubstringRate
open Theory.SubstringCrux Finset


private theorem chooseWeight (a q : ℕ) :
    ((a+q).choose q : ℝ) ≤ (2:ℝ)^(8*q) * (1/256+1)^(a+q) := by
  have pick : (1/256:ℝ)^q * ((a+q).choose q : ℝ) ≤ (1/256+1)^(a+q) := by
    rw [add_pow]
    have h := single_le_sum (s := range (a+q+1))
      (f := fun i => (1/256:ℝ)^i * 1^(a+q-i) * ((a+q).choose i : ℝ))
      (fun i _ => by positivity) (a := q) (mem_range.mpr (by omega))
    simpa only [one_pow, mul_one] using h
  rw [pow_mul, show (2:ℝ)^8 = 256 by norm_num]
  rw [one_div, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (by positivity), mul_comm _ ((256:ℝ)^q)] at pick
  simpa only [one_div] using pick

private theorem interpolateWeight (b d : ℕ) :
    ((32*(2+2^b) : ℝ)^d)^2 ≤ (2:ℝ)^((b+7)*d*2) := by
  have hb : (32*(2+2^b) : ℝ) ≤ 2^(b+7) := by
    rw [pow_add]
    have h : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
    linarith
  rw [pow_mul, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb _) _

/-- A binomial bound converts the finite profile inequality to a linear
degree estimate. The hypothesis on γ is equivalent at nonnegative γ
to γ ≥ 2^(-B/4)/2, expressed with natural powers only. -/
theorem linearOfProfiles {B a d b k : ℕ} {γ : ℝ}
    (size : a ≤ 9*B) (bias : 1 ≤ (4*γ^2)^2 * (2:ℝ)^B)
    (bound : 4*γ^2 * (2 : ℝ)^B ≤
      ((a + d*b*(k*2)).choose (d*b*(k*2)) : ℝ) * ((32*(2+2^b) : ℝ)^d)^2) :
    5*B ≤ (192*b*k + 24*(b+7))*d := by
  let q := d*b*(k*2)
  let t := (b+7)*d*2
  suffices 5*B ≤ 12*(8*q+t) by
    apply this.trans_eq
    unfold q t
    ring
  by_cases hq : q ≤ B
  · have hsmall : ((1/256:ℝ)+1)^((a+q)*12) ≤ (2:ℝ)^B := by
      calc
        _ ≤ ((1/256:ℝ)+1)^(120*B) := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) _
    have hi : 4*γ^2*(2:ℝ)^B ≤ (2:ℝ)^(8*q+t) * ((1/256:ℝ)+1)^(a+q) := by
      apply bound.trans
      apply (mul_le_mul (chooseWeight a q) (interpolateWeight b d) (by positivity)
        (by positivity)).trans_eq
      rw [pow_add]
      dsimp only [t]
      ring
    have h : (2:ℝ)^(6*B) ≤ (2:ℝ)^((8*q+t)*12+B) := by
      calc
        _ ≤ ((4*γ^2)^2 * (2:ℝ)^B)^6 * 2^(6*B) :=
          le_mul_of_one_le_left (by positivity) (one_le_pow₀ bias)
        _ = (4*γ^2 * (2:ℝ)^B)^12 := by rw [Nat.mul_comm 6 B, pow_mul]; ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hi 12
        _ ≤ (2:ℝ)^((8*q+t)*12+B) := by
          rw [mul_pow, pow_add _ ((8*q+t)*12), pow_mul _ (8*q+t)]
          exact mul_le_mul_of_nonneg_left (by rw [← pow_mul]; exact hsmall) (by positivity)
    have h' := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp h
    omega
  · omega

/-- The lower bound γ ≥ 2^(-n/1440) is given as a natural-power
inequality. No rounding of n/1440 or of B/4 is needed. -/
theorem biasForSwitches {B n : ℕ} {γ : ℝ}
    (size : n ≤ 360*B) (adv : 1 ≤ γ^1440 * (2:ℝ)^n) :
    1 ≤ (4*γ^2)^2 * (2:ℝ)^B := by
  have lo : 1 ≤ (γ^4 * (2:ℝ)^B)^360 := by
    apply adv.trans
    rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [Nat.mul_comm B 360, show 4*360 = 1440 by decide]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) size)
      (by positivity)
  have root : 1 ≤ γ^4 * (2:ℝ)^B := by
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : 360 ≠ 0)).mp
    rwa [one_pow]
  apply root.trans
  exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (γ^2)]) (by positivity)

/-- Numerical specialization to the path and interval counts of the
three-pass, five-bit encoding. The strict inequalities produce the
explicit constant 1/10^8 in terms of the binary input length n. -/
theorem explicitOfProfiles {B H n d : ℕ} {γ : ℝ}
    (size : H ≤ 9*B) (scale : n < 360*B)
    (adv : 1 ≤ γ^1440 * (2:ℝ)^n)
    (bound : 4*γ^2 * (2 : ℝ)^B ≤
      ((H + d*1815*(3*2)).choose (d*1815*(3*2)) : ℝ) * ((32*(2+2^1815) : ℝ)^d)^2) :
    B < 2^18*d ∧ n < 10^8*d := by
  have h := linearOfProfiles (d := d) (b := 1815) (k := 3)
    size (biasForSwitches scale.le adv) bound
  omega

/-- Failing to fit the next word size gives the two inequalities needed
for the numerical estimate. With m stages, there are m·2^m nonterminal
vertices, half as many switches and three passes of 2^m records each. -/
theorem encodingSize {m n B : ℕ} (large : 1680 ≤ n)
    (next : n < 15*(4*(m+1)+2)*2^(m+1)) (count : m*2^m = 2*B) :
    2*(m*2^m + 3*2^m + 2) ≤ 9*B ∧ n < 360*B := by
  have hm : 3 ≤ m := by
    by_contra h
    have cases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> norm_num at next <;> omega
  have wires : 8 ≤ 2^m := by
    exact pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2) hm
  have pass := Nat.mul_le_mul_right (2^m) hm
  have size : 2*(m*2^m + 3*2^m + 2) ≤ 9*B := by omega
  refine ⟨size, next.trans_le ?_⟩
  rw [pow_succ]
  nlinarith

/-- Explicit linear parity bound. Apart from the two word-size relations
and the switch and vertex counts, the remaining premises are entirely
finite. The signed predictor is tested on the whole Boolean cube for
boundedness, and on the represented queries for its pointwise margin. -/
theorem explicitPathIntervalBound {I J E W : Type*} {V : Type}
    [Fintype E] [Fintype W] [Fintype I] [Fintype V]
    (m n : ℕ) (large : 1680 ≤ n) (next : n < 15*(4*(m+1)+2)*2^(m+1))
    (switches : m*2^m = 2*Fintype.card W) (vertices : Fintype.card V = m*2^m)
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ 1815)
    (label : E → W) (value : E → Bool)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ network label value s i = true)
    (addr : ℕ → V) (cost : ∀ i, ∀ j ∈ D i, Pieces src dst addr (3*2^m) 3 (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ) (adv : 1 ≤ γ^1440 * (2:ℝ)^n)
    (margin : ∀ s, 2*γ ≤ parity s * predict S a (answers D e (network label value s))) :
    Fintype.card W < 2^18*d ∧ n < 10^8*d := by
  obtain ⟨size, scale⟩ := encodingSize large next switches
  rw [← vertices] at size
  exact explicitOfProfiles size scale adv
    (pathIntervalBound S a d hd hdeg bounded 1815 D e small label value src dst level
      forward det addr (3*2^m) 3 cost γ hγ margin)

end Theory.SubstringRate
