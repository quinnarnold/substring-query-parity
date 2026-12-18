module
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite parameter choice for the permutation construction

For fixed slack τ,
choose a minimum number R of passes and a fixed marker length parameter
k. Maximize m subject to fitting R passes, then maximize the number of
passes r for this m. Failure at m+1 gives a uniform bound on r, so a
constant k suffices. Failure at r+1 bounds the unused space at each
individual length, including both parities.
-/

@[expose] public section
namespace Theory.SubstringSizing

open Filter

/-- One marked field with a zero after each complete group of k−1 bits. -/
def width (h k m : ℕ) : ℕ := 2*k+2+h*m+h*m/(k-1)

/-- Minimum full length for the specified dimensions. -/
def total (q h k m r : ℕ) : ℕ := 2*(q^m*(r+1)*width h k m+(2*k+2))+1

private theorem last {j n : ℕ} (f : ℕ → ℕ) (g : ∀ i, i ≤ f i) (fit : f j ≤ n) :
    ∃ i, j ≤ i ∧ f i ≤ n ∧ n < f (i+1) := by
  let P := fun i => f i ≤ n
  let i := Nat.findGreatest P n
  have hj : j ≤ n := (g j).trans fit
  have ok : P j := fit
  refine ⟨i,Nat.le_findGreatest hj ok,Nat.findGreatest_spec hj ok,?_⟩
  apply Nat.lt_of_not_ge
  intro next
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self i) ((g _).trans next) next

variable {q h k m r R n : ℕ}

private theorem width_pos (h k m : ℕ) : 0 < width h k m := by
  unfold width
  positivity

private theorem choose {m₀ : ℕ} (hq : 0 < q) (hh : 1 ≤ h) (fit : total q h k m₀ R ≤ n) :
    ∃ m r, m₀ ≤ m ∧ R ≤ r ∧ total q h k m r ≤ n ∧
      n < total q h k m (r+1) ∧ n < total q h k (m+1) R := by
  have grow (j : ℕ) : j ≤ total q h k j R := by
    have lo : j ≤ width h k j := by
      unfold width
      have := Nat.zero_le (h*j/(k-1))
      have := Nat.le_mul_of_pos_left j hh
      omega
    have hi := lo.trans (Nat.le_mul_of_pos_left _ (show 0 < q^j*(R+1) by positivity))
    unfold total
    omega
  obtain ⟨m,hm,ok,next⟩ := last (fun j => total q h k j R) grow fit
  have more (j : ℕ) : j ≤ total q h k m j := by
    have hi := (Nat.le_mul_of_pos_left (j+1) (Nat.pow_pos hq : 0 < q^m)).trans
      (Nat.le_mul_of_pos_right _ (width_pos h k m))
    unfold total
    omega
  obtain ⟨r,hr,current,beyond⟩ := last (total q h k m) more ok
  exact ⟨m,r,hm,hr,current,beyond,next⟩

/-- The width increases by a factor of at most four in the next dimension,
including the possible insertion of additional stuffing bits. -/
private theorem passes (hm : 1 ≤ m)
    (fit : total q h k m r ≤ n) (next : n < total q h k (m+1) R) :
    r+1 < 4*q*(R+1) := by
  have wide : width h k (m+1) ≤ 4*width h k m := by
    have div := Nat.div_le_self (h*(m+1)) (k-1)
    have := Nat.zero_le (h*m/(k-1))
    have := Nat.le_mul_of_pos_right h hm
    unfold width
    rw [Nat.mul_add h m,Nat.mul_one] at div ⊢
    omega
  have strict : q^m*(r+1)*width h k m < q^(m+1)*(R+1)*width h k (m+1) := by
    unfold total at fit next
    omega
  have lt : (q^m*width h k m)*(r+1) < (q^m*width h k m)*(4*q*(R+1)) := by
    calc
      _ = q^m*(r+1)*width h k m := by ring
      _ < _ := strict
      _ ≤ q^(m+1)*(R+1)*(4*width h k m) := Nat.mul_le_mul_left _ wide
      _ = _ := by rw [pow_succ]; ring
  exact Nat.lt_of_mul_lt_mul_left lt

/-- Bounds on marker space and inserted zeros, kept integral. -/
private theorem overhead (tags : R ≤ k-1) (mark : R*(2*k+2) ≤ h*m) :
    R*width h k m ≤ (R+2)*(h*m) := by
  have zeros := (Nat.mul_le_mul_right (h*m/(k-1)) tags).trans (Nat.mul_div_le (h*m) (k-1))
  unfold width
  rw [Nat.mul_add,Nat.mul_add,Nat.add_mul]
  omega

variable {M D b F S : ℕ}

/-- Two complete copies fit. At most one additional pass and the final
marker remain uncharged. Count that marker as one more pass. -/
private theorem budget (hM : 1 ≤ M) (hb : 1 ≤ b) (hR : 2 ≤ R) (hr : R ≤ r)
    (bits : b ≤ F) (mark : D ≤ F) (loss : R*F ≤ (R+2)*b)
    (fit : 2*(M*(r+1)*F+D)+1 ≤ n) (next : n < 2*(M*(r+1+1)*F+D)+1) :
    2*M*r*b+2*M+1 ≤ n ∧ 2*R*(M*b) ≤ n ∧ n*R ≤ 2*M*r*b*(R+8) := by
  have low : 2*M*r*b+2*M+1 ≤ n := by
    calc
      _ ≤ 2*M*r*b+2*M*b+1 := by
        have := Nat.le_mul_of_pos_right (2*M) hb
        omega
      _ = 2*(M*(r+1)*b)+1 := by ring
      _ ≤ 2*(M*(r+1)*F+D)+1 := by
        have := Nat.mul_le_mul_left (M*(r+1)) bits
        omega
      _ ≤ _ := fit
  refine ⟨low,?_,?_⟩
  · have le := Nat.mul_le_mul_right b (Nat.mul_le_mul_left (2*M) hr)
    rw [show 2*R*(M*b) = 2*M*R*b by ring]
    omega
  have high : n ≤ 2*M*(r+3)*F := by
    have le := mark.trans (Nat.le_mul_of_pos_left F hM)
    rw [show 2*M*(r+3)*F = 2*(M*(r+1+1)*F+M*F) by ring]
    omega
  have slack : (r+3)*(R+2) ≤ r*(R+8) := by
    rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_add]
    omega
  calc
    _ ≤ 2*M*(r+3)*F*R := Nat.mul_le_mul_right _ high
    _ = 2*M*(r+3)*(R*F) := by ring
    _ ≤ 2*M*(r+3)*((R+2)*b) := Nat.mul_le_mul_left _ loss
    _ = 2*M*b*((r+3)*(R+2)) := by ring
    _ ≤ 2*M*b*(r*(R+8)) := Nat.mul_le_mul_left _ slack
    _ = _ := by ring

private theorem real_budget {τ : ℝ} (pos : 0 < τ) (hR : 2 ≤ R) (eps : 128 ≤ τ*R)
    (small : 2*R*(M*b) ≤ n) (high : n*R ≤ 2*q*h*S*(R+8)) :
    (n : ℝ) ≤ 2*q*h*S*(1+τ/16) ∧ (M : ℝ)*b ≤ τ*n/16 := by
  have high' : (n:ℝ)*R ≤ 2*q*h*S*(R+8) := by exact_mod_cast high
  have small' : 2*(R:ℝ)*(M*b) ≤ n := by exact_mod_cast small
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : 0 < (R:ℝ))
    calc
      _ ≤ _ := high'
      _ ≤ 2*q*h*S*((1+τ/16)*(R:ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith only [eps]) (by positivity)
      _ = _ := by ring
  have p : 0 ≤ (M:ℝ)*b := by positivity
  linarith only [p,mul_le_mul_of_nonneg_right eps p,mul_le_mul_of_nonneg_left small' pos.le]

private theorem estimates {τ : ℝ} (pos : 0 < τ) (hR : 2 ≤ R) (eps : 128 ≤ τ*R)
    (hq : 1 ≤ q) (hh : 1 ≤ h) (hm : 1 ≤ m) (hr : R ≤ r)
    (tags : R ≤ k-1) (large : R*(2*k+2) ≤ h*m)
    (fit : total q h k m r ≤ n) (next : n < total q h k m (r+1)) :
    let M := q^m
    let b := h*m
    let S := r*m*q^(m-1)
    2*(q*S+2*M+2) ≤ 3*n ∧ (n : ℝ) ≤ 2*q*h*S*(1+τ/16) ∧ (M : ℝ)*b ≤ τ*n/16 := by
  have hM : 1 ≤ q^m := Nat.pow_pos hq
  have hb : 1 ≤ h*m := Nat.mul_pos hh hm
  have bits : h*m ≤ width h k m :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have mark : 2*k+2 ≤ width h k m :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  obtain ⟨lo,small,high⟩ := budget hM hb hR hr bits mark (overhead tags large) fit next
  have key : 2*q^m*r*(h*m) = 2*q*h*(r*m*q^(m-1)) := by
    have e : q^m = q^(m-1)*q := by rw [← pow_succ,Nat.sub_add_cancel hm]
    rw [e]
    ring
  rw [key] at lo high
  refine ⟨?_,real_budget pos hR eps small high⟩
  have le : 2*(q*(r*m*q^(m-1))) ≤ 2*q*h*(r*m*q^(m-1)) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh)
  omega

/-- All layout, profile and rate conditions, with integral field length.
L is the length of one copy and e the length of the appended prefix. -/
def Feasible (τ : ℝ) (h n m r k L e : ℕ) : Prop :=
  let q := 2^h
  let b := h*m
  let M := q^m
  let D := 2*k+2
  let F := D+b+b/(k-1)
  let S := r*m*q^(m-1)
  1 ≤ m ∧ 1 ≤ r ∧ 2 ≤ k ∧ r+2 ≤ 2^(k-1) ∧ (e = 1 ∨ e = 2) ∧ n = 2*L+e ∧
  M*(r+1)*F+D ≤ L ∧ 2*(q*S+2*M+2) ≤ 3*n ∧
  (n : ℝ) ≤ 2*q*h*S*(1+τ/16) ∧ (M : ℝ)*b ≤ τ*n/16

/-- A sufficient starting length. The marker parameter k depends only
on h and R, and m starts large enough to amortize those markers. -/
def threshold (h R : ℕ) : ℕ :=
  let q := 2^h
  let k := h+R+3
  total q h k (R*(2*k+2)/h+1) R

/-- Finite form with an explicit threshold for any chosen pass minimum R. -/
theorem at_length {τ : ℝ} (pos : 0 < τ) (hh : 1 ≤ h) (hR : 2 ≤ R) (eps : 128 ≤ τ*R)
    (hn : threshold h R ≤ n) :
    ∃ m r k L e : ℕ, Feasible τ h n m r k L e := by
  let q : ℕ := 2^h
  let k := h+R+3
  have hq : 1 ≤ q := Nat.pow_pos (by decide)
  have hk : 2 ≤ k := by unfold k; omega
  have tags : R ≤ k-1 := by unfold k; omega
  obtain ⟨m,r,first,hr,fit,next,beyond⟩ :=
    choose (q := q) (m₀ := R*(2*k+2)/h+1) (k := k) (R := R) hq hh hn
  have hm : 1 ≤ m := (Nat.succ_pos _).trans_le first
  have large : R*(2*k+2) ≤ h*m :=
    (Nat.lt_mul_div_succ _ hh).le.trans (Nat.mul_le_mul_left h first)
  have capacity : r+2 ≤ 2^(k-1) := by
    calc
      r+2 ≤ 4*q*(R+1) := passes hm fit beyond
      _ ≤ 4*q*2^R := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
      _ = 2^(k-1) := by
        rw [show k-1 = 2+h+R by unfold k; omega,pow_add,pow_add]
        rfl
  have rest := estimates pos hR eps hq hh hm hr tags large fit next
  refine ⟨m,r,k,(n-1)/2,(n-1)%2+1,hm,by omega,hk,capacity,?_,?_,?_,rest⟩
  · omega
  · unfold total at fit
    omega
  · change q^m*(r+1)*width h k m+(2*k+2) ≤ (n-1)/2
    unfold total at fit
    omega

/-- Every sufficiently large integer length works with a fixed slack
and any positive number of bits per switch coordinate. -/
theorem sizing {τ : ℝ} (pos : 0 < τ) (small : τ ≤ 1) (hh : 1 ≤ h) :
    ∀ᶠ n : ℕ in atTop, ∃ m r k L e : ℕ, Feasible τ h n m r k L e := by
  let R := ⌈128/τ⌉₊
  have eps : 128 ≤ τ*R := by
    rw [mul_comm]
    exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  have hR : 2 ≤ R := by
    have h : (2:ℝ) ≤ R :=
      (show (2:ℝ) ≤ 128 by norm_num).trans
        (eps.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) small))
    exact_mod_cast h
  exact (eventually_ge_atTop (threshold h R)).mono fun _ => at_length pos hh hR eps

end Theory.SubstringSizing
end
