module
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-!
# Permutation switches for ordinary substring queries

A positive word length
is written as `k+1`. All indices start at zero. We use the binary field
for both address bits and the arithmetic of the parity statistic.
-/
namespace Theory.SubstringSwitch

abbrev Bit := ZMod 2
abbrev Word (m : ℕ) := Fin m → Bit
abbrev Setting (k : ℕ) := Fin (k+1) → Word k → Bit

variable {k : ℕ}

/-- Route `b r` to `r (b + c r)`. The switch label `r` is recoverable
as the first `k` bits of the destination. -/
def layer (c : Word k → Bit) : Equiv.Perm (Word (k+1)) where
  toFun w := Fin.snoc (Fin.tail w) (w 0 + c (Fin.tail w))
  invFun w := Fin.cons (w (Fin.last k) - c (Fin.init w)) (Fin.init w)
  left_inv w := by
    simp only [Fin.snoc_last,Fin.init_snoc,add_sub_cancel_right,Fin.cons_self_tail]
  right_inv w := by
    simp only [Fin.cons_zero,Fin.tail_cons,sub_add_cancel,Fin.snoc_init_self]

theorem layer_rule (c : Word k → Bit) (b : Bit) (r : Word k) :
    layer c (Fin.cons b r) = Fin.snoc r (b + c r) := by
  simp only [layer,Equiv.coe_fn_mk,Fin.cons_zero,Fin.tail_cons]

/-- The full permutation of the wires after `j` stages. At and after
the output layer it stays fixed. -/
def route (s : Setting k) : ℕ → Equiv.Perm (Word (k+1))
  | 0 => Equiv.refl _
  | j+1 =>
    if h : j < k+1 then (route s j).trans (layer (s ⟨j,h⟩))
    else route s j

def output (s : Setting k) := route s (k+1)

variable (s : Setting k) (t : Word (k+1))

theorem route_succ {j : ℕ} (hj : j < k+1) :
    route s (j+1) t =
      Fin.snoc (Fin.tail (route s j t)) (route s j t 0 + s ⟨j,hj⟩ (Fin.tail (route s j t))) := by
  rw [route,dite_eq_left hj]
  rfl

/-- Natural indexing, with a harmless default beyond the end of a word. -/
def read {m : ℕ} (x : Word m) (i : ℕ) : Bit := if h : i < m then x ⟨i,h⟩ else 0

@[simp] theorem read_val {m : ℕ} (x : Word m) (i : Fin m) : read x i.val = x i := by
  simp [read]

theorem read_lt {m i : ℕ} (x : Word m) (h : i < m) : read x i = x ⟨i,h⟩ :=
  dite_eq_left h

theorem shift {j i : ℕ} (hj : j < k+1) (hi : i < k) :
    read (route s (j+1) t) i = read (route s j t) (i+1) := by
  rw [route_succ s t hj,read_lt _ (show i < k+1 by omega),
      read_lt _ (show i+1 < k+1 by omega)]
  exact Fin.snoc_castSucc (α := fun _ : Fin (k+1) => Bit) _ _ ⟨i,hi⟩

/-- Common bits persist between any two layers, shifted left by
the distance between the layers. -/
theorem overlap {a b i : ℕ} (hab : a ≤ b) (hb : b ≤ k+1) (hi : i+b ≤ k+a) :
    read (route s b t) i = read (route s a t) (i+b-a) := by
  induction b,hab using Nat.le_induction generalizing i with
  | base => simp
  | succ b hab ih =>
    rw [shift s t (by omega) (by omega), ih (by omega) (by omega)]
    rw [show i+1+b-a = i+(b+1)-a by omega]

/-- The label at layer j is the length-`k+1` window of the input
followed by the output, starting at position j. -/
def window (x y : Word (k+1)) (j : ℕ) : Word (k+1) := fun i =>
  if j+i.val < k+1 then read x (j+i.val) else read y (j+i.val-(k+1))

theorem route_window {j : ℕ} (hj : j ≤ k+1) :
    route s j t = window t (output s t) j := by
  funext i
  rw [← read_val (route s j t) i,window]
  split
  · rw [overlap s t (Nat.zero_le j) hj (by omega),Nat.sub_zero,Nat.add_comm i.val j]
    rfl
  · rw [output,overlap s t hj le_rfl (by omega)]
    rw [show j+i.val-(k+1)+(k+1)-j = i.val by omega]

theorem lead (j : Fin (k+1)) : route s j.val t 0 = t j := by
  have hh := overlap s t (a := 0) (b := j.val) (i := 0) (by omega) (by omega) (by omega)
  simpa [read,route,j.isLt] using hh

/-- The j-th output bit is written by exactly the j-th switch layer. -/
theorem output_bit (j : Fin (k+1)) :
    output s t j = t j + s j (Fin.tail (route s j.val t)) := by
  have hh := overlap s t (a := j.val+1) (b := k+1) (i := j.val) (by omega) le_rfl (by omega)
  rw [show j.val+(k+1)-(j.val+1) = k by omega,read_val,
      read_lt _ (Nat.lt_succ_self k),route_succ s t j.isLt] at hh
  change output s t j = Fin.snoc (α := fun _ : Fin (k+1) => Bit) _ _ (Fin.last k) at hh
  rw [Fin.snoc_last, lead] at hh
  exact hh

open Finset

/-- The third pass's flag. Multiplication and summation are in
`ZMod 2`, so this is the binary inner product. -/
def flag {m : ℕ} (x y : Word m) : Bit := ∑ j, x j * y j

def statistic : Bit := ∑ x, flag x (output s x)

/-- With `m=k+1` this is exactly `m 2^(m-1)`. -/
def switchCount (k : ℕ) := (k+1) * 2^k

theorem switch_card : Fintype.card (Fin (k+1) × Word k) = switchCount k := by
  simp [switchCount,Word,Bit]

private theorem bit_sum (f : Bit → Bit) : (∑ b, f b) = f 0 + f 1 :=
  Fin.sum_univ_two f

/-- Instead of following two entire routes after a flip, reindex by
the permutation just before stage j. For fixed r the input with lead
zero contributes zero and the other contributes `1+s j r`. -/
theorem column_sum (j : Fin (k+1)) :
    (∑ t, t j * output s t j) = ∑ r, (1 + s j r) := by
  let e : Word (k+1) ≃ Bit × Word k :=
    (route s j.val).trans (Fin.consEquiv (fun _ : Fin (k+1) => Bit)).symm
  calc
    _ = ∑ p : Bit × Word k, p.1 * (p.1 + s j p.2) := by
      apply Fintype.sum_equiv e
      intro t
      change t j * output s t j =
        route s j.val t 0 * (route s j.val t 0 + s j (Fin.tail (route s j.val t)))
      rw [lead,output_bit]
    _ = _ := by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro r _
      rw [bit_sum]
      simp

/-- For every positive address length, parity of all the flags is the
XOR of all switches, offset by the number of switches modulo two. -/
theorem parity : statistic s = (switchCount k : Bit) + ∑ j, ∑ r, s j r := by
  unfold statistic flag
  rw [sum_comm]
  simp_rw [column_sum s, sum_add_distrib]
  simp [sum_const,nsmul_eq_mul,Word,Bit,switchCount]

/-- Change just one switch, leaving all other stages and suffixes fixed. -/
def toggle (j : Fin (k+1)) (r : Word k) : Setting k :=
  fun i w => s i w + if i = j ∧ w = r then 1 else 0

theorem parity_toggle (j : Fin (k+1)) (r : Word k) :
    statistic (toggle s j r) = statistic s + 1 := by
  rw [parity,parity]
  simp [toggle,sum_add_distrib,ite_and,add_assoc]

/-! ## Specifying a suffix of the input and a prefix of the output

Full words `x` and `y` represent partial queries. Only input indices
at least `a` and output indices strictly below `b` are prescribed.
Equivalently the two query lengths are `k+1-a` and `b`.
-/

def Suffix (a : ℕ) (x t : Word (k+1)) : Prop := ∀ i, a ≤ i.val → t i = x i

def Prefix (b : ℕ) (y u : Word (k+1)) : Prop := ∀ i, i.val < b → u i = y i

def Fits (a b : ℕ) (x y : Word (k+1)) : Prop :=
  ∃ t, Suffix a x t ∧ Prefix b y (output s t)

/-- One literal per queried stage, with both its location and bit
specified independently of the setting. -/
def Enables (x y : Word (k+1)) (j : Fin (k+1)) : Prop :=
  s j (Fin.tail (window x y j.val)) = y j - x j

variable (x y : Word (k+1))

theorem window_eq_iff (u : Word (k+1)) {j : ℕ} (hj : j ≤ k+1) :
    window t u j = window x y j ↔ Suffix j x t ∧ Prefix j y u := by
  constructor
  · intro hw
    constructor
    · intro i hi
      let p : Fin (k+1) := ⟨i.val-j,by omega⟩
      have hp : j+p.val = i.val := by dsimp [p]; omega
      simpa [window,hp,i.isLt] using congrFun hw p
    · intro i hi
      let p : Fin (k+1) := ⟨k+1+i.val-j,by omega⟩
      have hp : j+p.val = k+1+i.val := by dsimp [p]; omega
      simpa [window,hp,show ¬ k+1+i.val < k+1 by omega] using congrFun hw p
  · rintro ⟨hs,hp⟩
    funext i
    simp only [window]
    split
    · rename_i ht
      rw [read_lt _ ht,read_lt _ ht]
      exact hs _ (Nat.le_add_right _ _)
    · have hq : j+i.val-(k+1) < j := by omega
      rw [read_lt _ (hq.trans_le hj),read_lt _ (hq.trans_le hj)]
      exact hp _ hq

theorem route_eq_iff {j : ℕ} (hj : j ≤ k+1) :
    route s j t = window x y j ↔ Suffix j x t ∧ Prefix j y (output s t) := by
  rw [route_window s t hj,window_eq_iff _ _ _ _ hj]

theorem window_succ (j : Fin (k+1)) :
    window x y (j.val+1) = Fin.snoc (Fin.tail (window x y j.val)) (y j) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
    rw [Fin.snoc_last]
    simp [window,show j.val+1+k = k+1+j.val by omega]
  | cast i =>
    rw [Fin.snoc_castSucc]
    simp [window,Fin.tail,show j.val+1+i.val = j.val+(i.val+1) by omega]

/-- The literal is exactly the condition for the edge joining the
two successive windows to be enabled. -/
theorem step_iff (j : Fin (k+1)) :
    layer (s j) (window x y j.val) = window x y (j.val+1) ↔ Enables s x y j := by
  have hl : window x y j.val 0 = x j := by simp [window,j.isLt]
  rw [window_succ,Enables,eq_sub_iff_add_eq,add_comm _ (x j)]
  simp only [layer,Equiv.coe_fn_mk,hl]
  constructor
  · intro he
    simpa only [Fin.snoc_last] using congrFun he (Fin.last k)
  · intro he
    rw [he]


theorem route_step (j : Fin (k+1)) :
    route s (j.val+1) t = layer (s j) (route s j.val t) := by
  rw [route_succ s t j.isLt]
  rfl

/-- For every layer interval, the consecutive literals make the route
of a specified initial wire follow exactly the indicated windows. -/
theorem follows {a b : ℕ} (hab : a ≤ b) (hb : b ≤ k+1)
    (ha : route s a t = window x y a)
    (he : ∀ j : Fin (k+1), a ≤ j.val → j.val < b → Enables s x y j) :
    route s b t = window x y b := by
  induction b,hab using Nat.le_induction with
  | base => exact ha
  | succ b hab ih =>
    let j : Fin (k+1) := ⟨b,hb⟩
    have hprev := ih (by omega) (fun i hi hi' => he i hi (by omega))
    change route s (j.val+1) t = window x y (j.val+1)
    rw [route_step s t j,show route s j.val t = window x y j.val from hprev]
    exact (step_iff s x y j).mpr (he j hab (Nat.lt_succ_self b))

/-- Suffix and prefix agreement is equivalent to one conjunction of
switch literals, on exactly the layers from a inclusive to b exclusive.
The empty conjunction also covers combined lengths below the word length. -/
theorem partial_route {a b : ℕ} (ha : a ≤ k+1) (hb : b ≤ k+1) :
    Fits s a b x y ↔
      ∀ j : Fin (k+1), a ≤ j.val → j.val < b → Enables s x y j := by
  constructor
  · rintro ⟨t,hs,hp⟩ j haj hjb
    have hw (q : ℕ) (haq : a ≤ q) (hqb : q ≤ b) : route s q t = window x y q :=
      (route_eq_iff s t x y (hqb.trans hb)).mpr
        ⟨fun i hi => hs i (haq.trans hi),fun i hi => hp i (hi.trans_le hqb)⟩
    rw [← step_iff,← hw j.val haj hjb.le,← route_step]
    exact hw _ (by omega) hjb
  · intro he
    obtain ⟨t,ht⟩ := (route s a).surjective (window x y a)
    obtain ⟨hs,hp⟩ := (route_eq_iff s t x y ha).mp ht
    refine ⟨t,hs,?_⟩
    rcases le_total a b with hab | hba
    · exact ((route_eq_iff s t x y hb).mp (follows s t x y hab hb ht he)).2
    · exact fun i hi => hp i (hi.trans_le hba)

/-- A suffix of length `k+1-a` together with a prefix of length at
most `a` is always feasible. -/
theorem short_route {a b : ℕ} (ha : a ≤ k+1) (hba : b ≤ a) :
    Fits s a b x y := by
  apply (partial_route s x y ha (hba.trans ha)).mpr
  intro j haj hjb
  omega


/-- Once the total query length reaches the word length, any two
witnesses have the same wire at layer a and hence the same address. -/
theorem witness_unique {a b : ℕ} (ha : a ≤ k+1) (hab : a ≤ b)
    {u : Word (k+1)} (ht : Suffix a x t ∧ Prefix b y (output s t))
    (hu : Suffix a x u ∧ Prefix b y (output s u)) : t = u := by
  apply (route s a).injective
  have hw (w : Word (k+1)) (h : Suffix a x w ∧ Prefix b y (output s w)) :
      route s a w = window x y a :=
    (route_eq_iff s w x y ha).mpr ⟨h.1, fun i hi => h.2 i (hi.trans_le hab)⟩
  exact (hw _ ht).trans (hw _ hu).symm

theorem full_route : output s x = y ↔ ∀ j : Fin (k+1), Enables s x y j := by
  have h := partial_route s x y (Nat.zero_le _) le_rfl
  have hs (u : Word (k+1)) : Suffix 0 x u ↔ u = x :=
    ⟨fun h => funext fun i => h i (Nat.zero_le _), by rintro rfl i _; rfl⟩
  have hp (u : Word (k+1)) : Prefix (k+1) y u ↔ u = y :=
    ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩
  simpa [Fits,hs,hp] using h

theorem word_card (m : ℕ) : Fintype.card (Word m) = 2^m := by
  simp [Word,Bit]

theorem switch_count_eq (k : ℕ) :
    switchCount k = (k+1) * Fintype.card (Word (k+1)) / 2 := by
  rw [word_card,pow_succ,← Nat.mul_assoc,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  rfl

/-- The constant second pass contains an even number of flags.
The first pass contains only zeros and the last pass gives `statistic`. -/
theorem three_pass_parity :
    (∑ _ : Word (k+1), (0 : Bit)) + (∑ _ : Word (k+1), (1 : Bit)) + statistic s =
      (switchCount k : Bit) + ∑ j, ∑ r, s j r := by
  have htwo : (2 : Bit) = 0 := by decide
  rw [← parity]
  simp [sum_const,nsmul_eq_mul,pow_succ,htwo]

/-- For word lengths at least two the parity offset vanishes. -/
theorem parity_of_two_le (hk : 1 ≤ k) : statistic s = ∑ j, ∑ r, s j r := by
  have htwo : (2 : Bit) = 0 := by decide
  rw [parity]
  simp [switchCount,htwo,zero_pow (Nat.ne_of_gt hk)]

end Theory.SubstringSwitch
