module
public import Theory.SubstringBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform blocks in the quantum procedure for small advantage

A fixed list of prefix-query blocks implements the two
products on the full Boolean answer cube. For an actual hidden word
the last full query singles it out. The other product is evaluated
using uniqueness of its initial anchor. A final signed Hadamard map
removes exceptional candidates and mixes the two branches. Every
failure, including losses at this map, gives a fair bit.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringBoost

open Finset Theory.SubstringBlock Theory.SubstringPrefix Theory.SubstringParity
  Theory.SubstringQuantum Theory.SubstringTransfer
open scoped Classical

variable {a b t n : ℕ}

/-! ## Normalized uniform input and the query list -/

/-- Each candidate has the same amplitude in each branch. -/
def amp (n : ℕ) : ℝ := (Real.sqrt (2 * (2:ℝ)^n))⁻¹

def initial (n : ℕ) : X n → ℝ := fun _ => amp n

theorem amp_sq (n : ℕ) : amp n ^ 2 = (2 * (2:ℝ)^n)⁻¹ := by
  rw [amp,inv_pow,Real.sq_sqrt (by positivity)]

theorem normalized (n : ℕ) : weight (initial n) = 1 := by
  rw [weight]
  simp only [initial,amp_sq,sum_const,card_univ,nsmul_eq_mul,X,Fintype.card_prod,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_inv_cancel₀ (by positivity)

/-- Uniform input supported on the right branch for direct reconstruction. -/
def single (n : ℕ) : X n → ℝ :=
  fun s => if s.1 then (Real.sqrt ((2:ℝ)^n))⁻¹ else 0

/-- Each of the 2^n candidates has squared amplitude 1/2^n. -/
theorem single_weight (n : ℕ) : weight (single n) = 1 := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_bool]
  simp [single,inv_pow,Real.sq_sqrt (by positivity : 0 ≤ (2:ℝ)^n)]

theorem extend_fit (h : a+(t+1)*b ≤ n) : a+t*b+b ≤ n := by
  rwa [Nat.succ_mul,← Nat.add_assoc] at h

/-- Append the new query at each block end. The prefix lengths are
a+b, a+2b, …, a+tb, all bounded by n. -/
def blocks (hb : 0 < b) :
    (t : ℕ) → (a+t*b ≤ n) → List (Step (Question n) (X n) (J n b))
  | 0, _ => []
  | t+1, h => blocks hb t ((Nat.le_add_right _ b).trans (extend_fit h)) ++
    [step hb (extend_fit h)]

theorem blocks_length (hb : 0 < b) (fit : a+t*b ≤ n) :
    (blocks hb t fit).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [blocks,List.length_append,ih]; rfl

/-! ## Coordinate identities on every Boolean answer array -/

/-- The product of block-end indicators. -/
def left (a b t : ℕ) (y : Question n → Bool) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ range t, if y («prefix» x (a+j*b+b)) then 1 else 0

/-- The product of normalized sums of sibling differences. -/
def right (a b t : ℕ) (y : Question n → Bool) (x : Fin n → Bool) : ℝ :=
  ∏ j ∈ range t, D y (a+j*b) b x / Real.sqrt b

theorem right_eq (y : Question n → Bool) {x z : Fin n → Bool}
    (h : ∀ k : Fin n, k.val < a+t*b → x k = z k) :
    right a b t y x = right a b t y z := by
  unfold right
  apply prod_congr rfl
  intro j hj
  have le : a+j*b+b ≤ a+t*b := by
    rw [Nat.add_assoc,← Nat.succ_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp hj)) _
  rw [D_eq y (u:=a+j*b) (b:=b) (x:=x) (z:=z) (fun k hk => h k (hk.trans_le le))]

theorem run_left (hb : 0 < b) (fit : a+t*b ≤ n)
    (y : Question n → Bool) (x : Fin n → Bool) :
    run (blocks hb t fit) y (initial n) (false,x) = amp n * left a b t y x := by
  induction t with
  | zero => simp [blocks,run_nil,initial,left]
  | succ t ih =>
    rw [blocks,run_append,run_cons,run_nil,run_false,ih]
    rw [left,left,prod_range_succ,mul_assoc]

/-- A constant initial amplitude on the right branch is multiplied by
the product of normalized sums, independently of the left branch. -/
private theorem run_uniform_right (hb : 0 < b) (fit : a+t*b ≤ n)
    (v : X n → ℝ) (c : ℝ) (hv : ∀ x, v (true,x) = c)
    (y : Question n → Bool) (x : Fin n → Bool) :
    run (blocks hb t fit) y v (true,x) = c * right a b t y x := by
  induction t generalizing x with
  | zero => simp [blocks,run_nil,hv,right]
  | succ t ih =>
    rw [blocks,run_append,run_cons,run_nil,run_true]
    · rw [ih,right,right,prod_range_succ,mul_assoc]
    intro z w hz
    rw [ih,ih,right_eq y hz]

theorem run_right (hb : 0 < b) (fit : a+t*b ≤ n)
    (y : Question n → Bool) (x : Fin n → Bool) :
    run (blocks hb t fit) y (initial n) (true,x) = amp n * right a b t y x :=
  run_uniform_right hb fit (initial n) (amp n) (fun _ => rfl) y x

/-- On a true oracle the final block-end question tests the entire
candidate, without any uniqueness assumption. -/
theorem left_oracle (ht : 0 < t) (fit : n = a+t*b) (x z : Fin n → Bool) :
    left a b t (oracle x) z = if z = x then 1 else 0 := by
  by_cases h : z = x
  · subst z
    simp [left,oracle_prefix]
  have no : oracle x («prefix» z n) = false := Bool.eq_false_iff.mpr (mt (oracle_full x z).mp h)
  cases t with
  | zero => omega
  | succ t =>
    rw [Nat.succ_mul,← Nat.add_assoc] at fit
    rw [left,prod_range_succ,← fit,no]
    simp [h]

/-- A nonexceptional true word receives a factor √b at each block. -/
theorem right_oracle (hb : 0 < b) (fit : a+t*b ≤ n)
    {x : Fin n → Bool} (hx : ¬ Exceptional a x) :
    right a b t (oracle x) x = (Real.sqrt b)^t := by
  have ratio : (b:ℝ) / Real.sqrt b = Real.sqrt b := by
    apply (div_eq_iff (Real.sqrt_ne_zero'.mpr (by exact_mod_cast hb))).mpr
    exact (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  calc
    _ = ∏ _ ∈ range t, Real.sqrt b := by
      unfold right
      apply prod_congr rfl
      intro j hj
      have le : a+j*b+b ≤ a+t*b := by
        rw [Nat.add_assoc,← Nat.succ_mul]
        exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (mem_range.mp hj)) _
      rw [D_oracle (le.trans fit) (Nat.le_add_right _ _) hx,ratio]
    _ = _ := by simp

/-- Measuring the right branch directly recovers a nonexceptional word
with probability b^t / 2^n, even when the blocks stop before the last bit. -/
theorem single_hit (hb : 0 < b) (fit : a+t*b ≤ n)
    {x : Fin n → Bool} (hx : ¬ Exceptional a x) :
    (run (blocks hb t fit) (oracle x) (single n) (true,x))^2 =
      ((Real.sqrt b)^t)^2 / (2:ℝ)^n := by
  rw [run_uniform_right hb fit (single n) (Real.sqrt ((2:ℝ)^n))⁻¹ (fun _ => rfl),
    right_oracle hb fit hx,mul_pow,inv_pow,Real.sq_sqrt (by positivity),div_eq_mul_inv,mul_comm]

/-! ## Signed Hadamard and the final reading -/

/-- Zero both output rows at each exceptional candidate. Otherwise
the row labeled f(x) takes the sum and the other takes the difference. -/
def finish (a : ℕ) (f : (Fin n → Bool) → Bool) (s z : X n) : ℝ :=
  if Exceptional a s.2 then 0 else
    (if (false,s.2) = z then 1 / Real.sqrt 2 else 0) +
    (if (true,s.2) = z then (if f s.2 = s.1 then 1 else -1) / Real.sqrt 2 else 0)

theorem finish_apply (a : ℕ) (f : (Fin n → Bool) → Bool)
    (v : X n → ℝ) (i : Bool) (x : Fin n → Bool) :
    applyR (finish a f) v (i,x) =
      if Exceptional a x then 0 else
        (v (false,x) + (if f x = i then 1 else -1) * v (true,x)) / Real.sqrt 2 := by
  by_cases h : Exceptional a x
  · simp [applyR,finish,h]
  by_cases he : f x = i <;> simp [applyR,finish,h,he,add_mul,sum_add_distrib,ite_mul] <;> ring

private theorem finish_pair (a : ℕ) (f : (Fin n → Bool) → Bool)
    (v : X n → ℝ) (x : Fin n → Bool) :
    applyR (finish a f) v (true,x)^2 + applyR (finish a f) v (false,x)^2 ≤
      v (true,x)^2 + v (false,x)^2 := by
  rw [finish_apply,finish_apply]
  by_cases hx : Exceptional a x
  · simpa only [hx,ite_true,zero_pow (by decide : 2 ≠ 0),add_zero] using
      add_nonneg (sq_nonneg (v (true,x))) (sq_nonneg (v (false,x)))
  apply le_of_eq
  cases h : f x <;> simp [hx,div_pow,Real.sq_sqrt] <;> ring

theorem finish_contracts (a : ℕ) (f : (Fin n → Bool) → Bool) : Contracts (finish a f) := by
  intro v
  simp only [weight,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib]
  exact sum_le_sum (fun x _ => finish_pair a f v x)

/-- The successful output probabilities differ by twice the original
cross term, with the sign determined by the requested Boolean value. -/
private theorem finish_shift (a : ℕ) (f : (Fin n → Bool) → Bool)
    (v : X n → ℝ) (x : Fin n → Bool) :
    (applyR (finish a f) v (true,x)^2 - applyR (finish a f) v (false,x)^2) / 2 =
      if Exceptional a x then 0 else (if f x then 1 else -1) * v (false,x) * v (true,x) := by
  rw [finish_apply,finish_apply]
  by_cases hx : Exceptional a x
  · simp [hx]
  cases h : f x <;> simp [hx,div_pow,Real.sq_sqrt] <;> ring

/-- All missing mass is included at fair odds. The excess above a
fair guess is exactly the signed cross term on nonexceptional candidates. -/
theorem finish_rate (a : ℕ) (f : (Fin n → Bool) → Bool) (v : X n → ℝ) :
    (1 - weight (applyR (finish a f) v)) / 2 +
      (∑ s : X n, if s.1 then (applyR (finish a f) v s)^2 else 0) =
    1/2 + ∑ x, if Exceptional a x then 0 else (if f x then 1 else -1) * v (false,x) * v (true,x) := by
  let w := applyR (finish a f) v
  have good : (∑ s : X n, if s.1 then w s ^ 2 else 0) = ∑ x, w (true,x)^2 := by
    simp [Fintype.sum_prod_type]
  have whole : weight w = (∑ x, w (true,x)^2) + (∑ x, w (false,x)^2) := by
    rw [weight,Fintype.sum_prod_type,Fintype.sum_bool]
  rw [good,whole]
  calc
    _ = 1/2 + ((∑ x, w (true,x)^2) - (∑ x, w (false,x)^2)) / 2 := by ring
    _ = _ := by
      rw [← sum_sub_distrib,div_eq_mul_inv (∑ _, _) 2,sum_mul]
      congr 1
      apply sum_congr rfl
      intro x _
      rw [← div_eq_mul_inv]
      exact finish_shift a f v x

/-! ## The actual procedure -/

/-- The acceptance formula on every answer array. This is the
uniform-block formula, written so that the excess above 1/2
is displayed. -/
theorem boost_cube {W : Type*} [Fintype W] (eX : X n ↪ W) (eJ : J n b ↪ W)
    (hb : 0 < b) (fit : a+t*b ≤ n) (f : (Fin n → Bool) → Bool) :
    ∃ p : Procedure (Question n) W Bool t, ∃ v, mass v = 1 ∧ ∀ y,
      p.prob v y (· = true) = 1/2 +
        (∑ x, if Exceptional a x then 0 else
          (if f x then 1 else -1) * left a b t y x * right a b t y x) / (2*(2:ℝ)^n) := by
  have compiled := compileWith eX eJ eX (blocks hb t fit) (initial n) (normalized n)
    (finish a f) (finish_contracts a f) Prod.fst
  rw [blocks_length] at compiled
  obtain ⟨p,v,hv,hp⟩ := compiled
  refine ⟨p,v,hv,fun y => ?_⟩
  rw [hp,finish_rate,div_eq_mul_inv (∑ _, _),sum_mul]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : Exceptional a x
  · simp [hx]
  rw [ite_eq_right hx,ite_eq_right hx,run_left,run_right,← amp_sq]
  ring

/-- Uniform-block quantum procedure. It has zero advantage on the
exceptional inputs and advantage (√b)^t / (2 · 2^n) on every other
input. The two supplied embeddings into the workspace may overlap. -/
theorem boost {W : Type*} [Fintype W] (eX : X n ↪ W) (eJ : J n b ↪ W)
    (hb : 0 < b) (ht : 0 < t) (fit : n = a+t*b) (f : (Fin n → Bool) → Bool) :
    ∃ p : Procedure (Question n) W Bool t, ∃ v, mass v = 1 ∧ ∀ x,
      p.prob v (oracle x) (· = true) = if Exceptional a x then 1/2 else
        1/2 + (if f x then 1 else -1) * ((Real.sqrt b)^t / (2*(2:ℝ)^n)) := by
  obtain ⟨p,v,hv,hp⟩ := boost_cube eX eJ hb fit.ge f
  refine ⟨p,v,hv,fun x => ?_⟩
  rw [hp,sum_eq_single x]
  · by_cases hx : Exceptional a x
    · simp [hx]
    rw [ite_eq_right hx,ite_eq_right hx,right_oracle hb fit.ge hx,left_oracle ht fit]
    simp only [ite_true]
    ring
  · intro z _ hz
    simp [left_oracle ht fit,hz]
  · simp

end Theory.SubstringBoost
end
end
