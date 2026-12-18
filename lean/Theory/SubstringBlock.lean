module
public import Theory.SubstringHaar
public import Theory.SubstringTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# One block of prefix queries

The input register contains a
branch bit and a whole candidate word. On branch zero we keep the
answer to the final prefix query of the block. On branch one a single
query in superposition supplies one phase per level. The Haar map
recovers the differences for all levels with the required square-root
normalization. Both real maps contract on arbitrary inputs.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringBlock

open Finset Theory.SubstringPrefix Theory.SubstringHaar Theory.SubstringParity
  Theory.SubstringTransfer

variable {n u b a : ℕ}

abbrev X (n : ℕ) := Bool × (Fin n → Bool)
abbrev J (n b : ℕ) := (Fin n → Bool) ⊕ (Fin b × (Fin n → Bool))

/-! ## The difference sum -/

/-- Zero-based index of the last bit in the j-th prefix. -/
def level (fit : u+b ≤ n) (j : Fin b) : Fin n := ⟨u+j.val,by omega⟩

theorem level_injective (fit : u+b ≤ n) : Function.Injective (level fit) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- At a level, subtract the answer for the sibling from the answer
for the candidate prefix. -/
def diff (y : Question n → Bool) (i : Fin n) (x : Fin n → Bool) : ℝ :=
  (if y («prefix» x (i.val+1)) then 1 else 0) -
  (if y («prefix» (flipBit i x) (i.val+1)) then 1 else 0)

/-- Difference sum for a block following the first u letters.
Out-of-range blocks are assigned value zero. -/
def D (y : Question n → Bool) (u b : ℕ) (x : Fin n → Bool) : ℝ :=
  if fit : u+b ≤ n then ∑ j : Fin b, diff y (level fit j) x else 0

theorem D_eq (y : Question n → Bool) {x z : Fin n → Bool}
    (h : ∀ k : Fin n, k.val < u+b → x k = z k) : D y u b x = D y u b z := by
  unfold D
  split
  · rename_i fit
    apply sum_congr rfl
    intro j _
    let i := level fit j
    have near : ∀ k : Fin n, k.val < i.val+1 → x k = z k := by
      intro k hk
      apply h
      simp only [i,level] at hk
      omega
    have flipped : ∀ k : Fin n, k.val < i.val+1 → flipBit i x k = flipBit i z k := by
      intro k hk
      simp only [flipBit,near k hk]
    rw [diff,diff,prefix_eq near,prefix_eq flipped]
  rfl

theorem D_oracle (fit : u+b ≤ n) (ha : a ≤ u) {x : Fin n → Bool} (hx : ¬ Exceptional a x) :
    D (oracle x) u b x = (b:ℝ) := by
  have eq (j : Fin b) : diff (oracle x) (level fit j) x = 1 := by
    have hj : a ≤ (level fit j).val := ha.trans (Nat.le_add_right _ _)
    simp [diff,oracle_prefix,oracle_flip hx _ hj]
  simp [D,fit,eq]

/-! ## Both branches before and after a bit query -/

/-- The left branch asks the prefix at block end. On the right,
the query address is controlled by a level. -/
def label (u : ℕ) : J n b → Question n
  | .inl x => «prefix» x (u+b)
  | .inr (j,x) => «prefix» x (u+j.val+1)

/-- Entries of the unit vector corresponding to the minus state. -/
def phase (t : Bool) : ℝ := if t then -1 / Real.sqrt 2 else 1 / Real.sqrt 2

/-- The left answer target is zero. The right target is the minus
state, replicated uniformly over b distinct level labels. -/
def pre (n b : ℕ) (a : J n b × Bool) (s : X n) : ℝ :=
  match a.1 with
  | .inl x => if (false,x) = s then (if a.2 then 0 else 1) else 0
  | .inr (_,x) => if (true,x) = s then phase a.2 / Real.sqrt b else 0

/-- Keep answer one on the left. On the right take the inner product
with the minus state and then sum the negated level projections. -/
def post (fit : u+b ≤ n) (s : X n) (a : J n b × Bool) : ℝ :=
  if s.1 then
    match a.1 with
    | .inl _ => 0
    | .inr (j,z) => -P (level fit j) s.2 z * phase a.2
  else if (Sum.inl s.2,true) = a then 1 else 0

private theorem pre_left (v : X n → ℝ) (x : Fin n → Bool) (t : Bool) :
    applyR (pre n b) v (.inl x,t) = (if t then 0 else 1) * v (false,x) := by
  simp [applyR,pre,ite_mul]

private theorem pre_right (v : X n → ℝ) (j : Fin b) (x : Fin n → Bool) (t : Bool) :
    applyR (pre n b) v (.inr (j,x),t) = (phase t / Real.sqrt b) * v (true,x) := by
  simp [applyR,pre,ite_mul]

private theorem post_left (fit : u+b ≤ n) (v : J n b × Bool → ℝ) (x : Fin n → Bool) :
    applyR (post fit) v (false,x) = v (.inl x,true) := by
  simp [applyR,post,ite_mul]

private def readPhase (v : J n b × Bool → ℝ) (j : Fin b) (x : Fin n → Bool) : ℝ :=
  phase true * v (.inr (j,x),true) + phase false * v (.inr (j,x),false)

private theorem post_right (fit : u+b ≤ n) (v : J n b × Bool → ℝ) (x : Fin n → Bool) :
    applyR (post fit) v (true,x) = -(∑ j, ∑ z, P (level fit j) x z * readPhase v j z) := by
  rw [applyR,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [post,ite_true,zero_mul,sum_const_zero,zero_add,Fintype.sum_bool,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro z _
  unfold readPhase
  ring


/-! ## Norm estimates independent of the oracle -/

private theorem input_weight (v : X n → ℝ) :
    weight v = (∑ x, v (false,x)^2) + (∑ x, v (true,x)^2) := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_bool,add_comm]

private theorem query_weight (v : J n b × Bool → ℝ) :
    weight v =
      (∑ x, (v (.inl x,true)^2 + v (.inl x,false)^2)) +
      (∑ j, ∑ x, (v (.inr (j,x),true)^2 + v (.inr (j,x),false)^2)) := by
  rw [weight,Fintype.sum_prod_type,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

private theorem scaled_unit (hb : 0 < b) (v : ℝ) :
    (b:ℝ) * (((phase true / Real.sqrt b) * v)^2 + ((phase false / Real.sqrt b) * v)^2) =
      v^2 := by
  have pos : (b:ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  simp only [phase,ite_true,Bool.false_eq_true,ite_false,mul_pow,div_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sq_sqrt (Nat.cast_nonneg b)]
  field_simp
  ring

/-- Preparation preserves all squared norms, including for the
single-level block. -/
theorem pre_isometry (hb : 0 < b) (v : X n → ℝ) :
    weight (applyR (pre n b) v) = weight v := by
  rw [query_weight,input_weight]
  congr 1
  · simp [pre_left]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [pre_right,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact scaled_unit hb _

private theorem minus_le (x y : ℝ) : (phase true * x + phase false * y)^2 ≤ x^2+y^2 := by
  have eq : phase true * x + phase false * y = (y-x) / Real.sqrt 2 := by
    simp [phase]
    ring
  rw [eq,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith [sq_nonneg (x+y)]

theorem post_contracts (fit : u+b ≤ n) : Contracts (post fit) := by
  intro v
  rw [input_weight,query_weight]
  apply add_le_add
  · apply sum_le_sum
    intro x _
    rw [post_left]
    exact le_add_of_nonneg_right (sq_nonneg _)
  simp only [post_right,neg_sq]
  apply (contract (level fit) (level_injective fit) (readPhase v)).trans
  exact sum_le_sum (fun _ _ => sum_le_sum (fun _ _ => minus_le _ _))

/-- Both branches take exactly one bit query in the real contraction
model, with a shared target register. -/
def step (hb : 0 < b) (fit : u+b ≤ n) : Step (Question n) (X n) (J n b) where
  label := label u
  pre := pre n b
  post := post fit
  pre_le := fun v => (pre_isometry hb v).le
  post_le := post_contracts fit


/-! ## Evaluation on any Boolean answer array -/

theorem run_false (hb : 0 < b) (fit : u+b ≤ n) (y : Question n → Bool)
    (v : X n → ℝ) (x : Fin n → Bool) :
    (step hb fit).run y v (false,x) =
      v (false,x) * (if y («prefix» x (u+b)) then 1 else 0) := by
  change applyR (post fit) (answer (label u) y (applyR (pre n b) v)) (false,x) = _
  rw [post_left]
  cases h : y («prefix» x (u+b)) <;> simp [answer,label,h,pre_left]

private theorem phase_response (t : Bool) (c d : ℝ) :
    phase true * ((phase (if t then !true else true) / d) * c) +
    phase false * ((phase (if t then !false else false) / d) * c) =
      (c / d) * (if t then -1 else 1) := by
  have neg : phase true = -phase false := by simp [phase,div_eq_mul_inv]
  have unit : phase true^2 + phase false^2 = 1 := by
    simp [phase,div_pow,Real.sq_sqrt]
    norm_num
  calc
    _ = (c / d) * (if t then -1 else 1) * (phase true^2 + phase false^2) := by
      cases t <;> simp [neg] <;> ring
    _ = _ := by rw [unit,mul_one]

private theorem read_answer (fit : u+b ≤ n) (y : Question n → Bool) (v : X n → ℝ)
    (j : Fin b) (x : Fin n → Bool) :
    readPhase (answer (label u) y (applyR (pre n b) v)) j x =
      (v (true,x) / Real.sqrt b) *
        (if y («prefix» x ((level fit j).val+1)) then -1 else 1) := by
  simp only [readPhase,answer,label,pre_right,level]
  exact phase_response _ _ _

/-- On branch one, input amplitudes may be arbitrary functions of
the preceding prefix. Each level can then apply its Haar projection
without changing that weight. -/
theorem run_true (hb : 0 < b) (fit : u+b ≤ n) (y : Question n → Bool)
    (v : X n → ℝ)
    (hw : ∀ x z, (∀ k : Fin n, k.val < u → x k = z k) → v (true,x) = v (true,z))
    (x : Fin n → Bool) :
    (step hb fit).run y v (true,x) = v (true,x) * (D y u b x / Real.sqrt b) := by
  change applyR (post fit) (answer (label u) y (applyR (pre n b) v)) (true,x) = _
  rw [post_right,D,dite_eq_left fit,div_eq_mul_inv,sum_mul,mul_sum,← sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  let i := level fit j
  let w (z : Fin n → Bool) := v (true,z) / Real.sqrt b
  let p (z : Fin n → Bool) := y («prefix» z (i.val+1))
  have prior (z t : Fin n → Bool) (h : ∀ k : Fin n, k.val < i.val → z k = t k) :
      w z = w t := by
    have left : u ≤ i.val := Nat.le_add_right _ _
    simp only [w,hw z t (fun k hk => h k (hk.trans_le left))]
  have thru (z t : Fin n → Bool) (h : ∀ k : Fin n, k.val < i.val+1 → z k = t k) :
      p z = p t := congrArg y (prefix_eq h)
  simp only [read_answer fit]
  rw [action i w p prior thru x]
  unfold w p i diff
  ring

end Theory.SubstringBlock
end
end
