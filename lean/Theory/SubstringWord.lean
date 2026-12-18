module
public import Theory.SubstringRecords
public import Theory.SubstringRoutes
import Mathlib.Tactic.Ring

/-!
# Encoding the three passes and computing their parity

The record order is any enumeration of the addresses, repeated three
times. A five-bit code makes each non-flag symbol and flag zero have
even weight, with one odd-weight word for flag one. All padding bits
are zero. We compute parity over the actual binary stream including
the truncated last separator.
-/
@[expose] public section
noncomputable section
namespace Theory.SubstringWord
open Theory.SubstringTags Theory.SubstringRecords Theory.SubstringRoutes
open Theory.SubstringPhase Theory.SubstringCrux
open Finset

variable {k L n m : ℕ}

theorem alphabet : Fintype.card (Option Letter) ≤ 11 := by
  have ht : Fintype.card Tag = 5 := by decide
  simp [Letter,ht,Bit,SubstringSwitch.Bit]

/-- Fixed-length code with all-zero separator. The nine ordinary
nonseparator words have weight two and the odd flag has weight one. -/
def code : Option Letter → Fin 5 → Bool
  | none => fun _ => false
  | some (.A,b) => if b = 0 then ![true,true,false,false,false]
      else ![true,false,true,false,false]
  | some (.B,b) => if b = 0 then ![true,false,false,true,false]
      else ![true,false,false,false,true]
  | some (.C,b) => if b = 0 then ![false,true,true,false,false]
      else ![false,true,false,true,false]
  | some (.D,b) => if b = 0 then ![false,true,false,false,true]
      else ![false,false,true,true,false]
  | some (.F,b) => if b = 0 then ![false,false,true,false,true]
      else ![true,false,false,false,false]

theorem code_zero (i : Fin 5) : code none i = false := rfl

theorem code_injective : Function.Injective code := by
  unfold Function.Injective
  decide

def mark : Option Letter → Bit
  | some (.F,b) => b
  | _ => 0

theorem code_weight : ∀ u : Option Letter, (∑ i, toBit (code u i)) = mark u := by
  decide

/-- The sum over a sequence of fixed-width blocks. -/
theorem blocks (q w : ℕ) (f : ℕ → Bit) :
    ∑ i ∈ range (q*w), f i = ∑ t ∈ range q, ∑ p ∈ range w, f (t*w+p) := by
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]


/-- The binary stream has the parity of all its complete codes,
including when there is a partial separator at its end. -/
theorem encoded_sum (x : Fin L → Option Letter) (r : ℕ) :
    (∑ i ∈ range (5*L+r), toBit (encoded code x i)) = ∑ i, mark (x i) := by
  rw [Nat.mul_comm 5 L,sum_range_add,blocks]
  have hzero : (∑ i ∈ range r, toBit (encoded code x (L*5+i))) = 0 := by
    apply sum_eq_zero
    intro i _
    simp [encoded, show ¬(L*5+i)/5 < L by omega,toBit]
  rw [hzero,add_zero,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro t _
  rw [← code_weight,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  have hdiv : (t.val*5+i.val)/5 = t.val := by omega
  have hmod : (t.val*5+i.val)%5 = i.val := by omega
  simp [encoded,hdiv,hmod,t.isLt]

theorem mark_letter (t y : Word m) (f : Bit) (p : ℕ) :
    mark (some (letter t y f p)) = if p = 2*m then f else 0 := by
  unfold letter
  split_ifs <;> first | rfl | omega

/-- A single record contributes exactly its flag, independently
of the address, output and separator. -/
theorem record_sum {X : Type*} {N : ℕ} (address : ℕ → Word m)
    (output : X → ℕ → Word m) (flag : X → ℕ → Bit) (s : X) {t : ℕ} (ht : t < N) :
    (∑ p ∈ range (width m),
      mark (recordStream N address output flag s (t*width m+p))) = flag s t := by
  rw [sum_eq_single (2*m)]
  · rw [inside s _ _ ht (by omega),mark_letter,ite_eq_left rfl]
  · intro p hp hne
    have h : p < 4*m+2 := mem_range.mp hp
    by_cases hq : p < 4*m+1
    · rw [inside s _ _ ht hq,mark_letter,ite_eq_right hne]
    · rw [show p = 4*m+1 by omega,separator]
      rfl
  · intro h
    exact False.elim (h (mem_range.mpr (by unfold width; omega)))


/-- Any extra complete separator codes contribute zero. -/
theorem base_sum {X : Type*} {N : ℕ} (address : ℕ → Word m)
    (output : X → ℕ → Word m) (flag : X → ℕ → Bit) (s : X)
    (hl : N * width m ≤ L) :
    (∑ i, mark (baseStream L N address output flag s i)) =
      ∑ t ∈ range N, flag s t := by
  let f := fun i => mark (recordStream N address output flag s i)
  change ∑ i : Fin L, f i.val = _
  rw [Fin.sum_univ_eq_sum_range,← sum_range_add_sum_Ico f hl,blocks]
  have htail : (∑ i ∈ Ico (N * width m) L, f i) = 0 := by
    apply sum_eq_zero
    intro i hi
    have hq := (Nat.le_div_iff_mul_le (width_pos m)).mpr (mem_Ico.mp hi).1
    simp [f,recordStream,not_lt.mpr hq,mark]
  rw [htail,add_zero]
  apply sum_congr rfl
  exact fun t ht => record_sum address output flag s (mem_range.mp ht)

/-- Any order of the addresses may be used, fixed before the setting. -/
abbrev Order (k : ℕ) := Fin (2^(k+1)) ≃ Word (k+1)

def enumeration (k : ℕ) : Order k :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,SubstringSwitch.word_card])

variable (A : Order k) (s : Switch k → Bool)

def address (t : ℕ) : Word (k+1) := A ⟨t % 2^(k+1),Nat.mod_lt _ (by positivity)⟩

def output (t : ℕ) : Word (k+1) := SubstringSwitch.output (setting s) (address A t)

def flag (t : ℕ) : Bit :=
  if t < 2^(k+1) then 0 else if t < 2*2^(k+1) then 1
  else SubstringSwitch.flag (address A t) (output A s t)

def stream (L : ℕ) (A : Order k) (s : Switch k → Bool) : Fin L → Option Letter :=
  baseStream L (3*2^(k+1)) (address A) (output A) (flag A) s

def addr (t : ℕ) : Vertex k := (0,address A t)

theorem address_pass (p : ℕ) (i : Fin (2^(k+1))) :
    address A (p*2^(k+1)+i.val) = A i := by
  simp [address, Nat.mul_comm p, Nat.mod_eq_of_lt i.isLt]

theorem layout (hl : 3*2^(k+1)*width (k+1) ≤ L) :
    Layout (SubstringSwitch.output (setting s)) (3*2^(k+1)) (address A)
      (flag A s) (padded none (stream L A s)) := by
  rw [stream,padded_eq hl]
  intro j
  rfl


/-- The first two passes exhibit both possible flags at every address. -/
theorem covered : Covered (3*2^(k+1)) (address A) (flag A s) := by
  intro t f
  obtain ⟨i,rfl⟩ := A.surjective t
  have bit_cases : ∀ z : Bit, z = 0 ∨ z = 1 := by decide
  rcases bit_cases f with rfl | rfl
  · refine ⟨0*2^(k+1)+i.val,by omega,address_pass A 0 i,?_⟩
    simp [flag,i.isLt]
  · refine ⟨1*2^(k+1)+i.val,by omega,address_pass A 1 i,?_⟩
    unfold flag
    split_ifs <;> first | rfl | omega

/-- Two occurrences of the same address in the same pass coincide. -/
theorem copies (z : Word (k+1)) :
    ((range (3*2^(k+1))).filter fun t => address A t = z).card ≤ 3 := by
  have hpos : 0 < 2^(k+1) := by positivity
  apply le_trans _ (card_range 3).le
  apply card_le_card_of_injOn (fun t => t / 2^(k+1))
  · intro t ht
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hpos).mpr
      (mem_range.mp (mem_filter.mp ht).1))
  · intro t ht u hu he
    have h := A.injective ((mem_filter.mp ht).2.trans (mem_filter.mp hu).2.symm)
    have hr : t % 2^(k+1) = u % 2^(k+1) := congrArg Fin.val h
    exact (Nat.mod_add_div t (2^(k+1))).symm.trans
      ((congrArg₂ (· + ·) hr (congrArg (2^(k+1) * ·) he)).trans (Nat.mod_add_div _ _))

theorem flag_eq (t : ℕ) (_ : t < 3*2^(k+1)) (s s' : Switch k → Bool)
    (h : output A s t = output A s' t) : flag A s t = flag A s' t := by
  simp only [flag,h]

theorem path (t : ℕ) (_ : t < 3*2^(k+1)) (y : Word (k+1)) (b : ℕ)
    (hb : b ≤ k+1) :
    ∃ α v, Path src dst (some (addr A t)) v α ∧ (b = k+1 → v = none) ∧
      ∀ s : Switch k → Bool, SubstringSwitch.Prefix b y (output A s t) ↔
        Enabled (network label value s) α :=
  prefix_path (address A t) y hb


/-- Reindex the three blocks by addresses. The only setting-dependent
pass has sum equal to the binary inner-product statistic. -/
theorem flag_sum :
    (∑ t ∈ range (3*2^(k+1)), flag A s t) = SubstringSwitch.statistic (setting s) := by
  let M := 2^(k+1)
  let F := fun p => ∑ i ∈ range M, flag A s (p*M+i)
  have h0 : F 0 = 0 := by
    apply sum_eq_zero
    intro i hi
    have hi' : i < 2^(k+1) := mem_range.mp hi
    simp [flag,hi']
  have h1 : F 1 = 0 := by
    have h : F 1 = ∑ _ ∈ range M, (1 : Bit) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      unfold flag
      dsimp [M] at *
      split_ifs <;> first | rfl | omega
    rw [h]
    have htwo : (2 : Bit) = 0 := by decide
    simp [sum_const,nsmul_eq_mul,M,pow_succ,htwo]
  have h2 : F 2 = SubstringSwitch.statistic (setting s) := by
    dsimp [F,M]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_equiv A
    intro i
    have h : ¬2*2^(k+1)+i.val < 2^(k+1) := by omega
    have h' : ¬2*2^(k+1)+i.val < 2*2^(k+1) := by omega
    simp only [flag,ite_eq_right h,ite_eq_right h',output,address_pass]
  rw [blocks]
  change ∑ p ∈ range 3, F p = _
  simp [sum_range_succ,h0,h1,h2]

theorem stream_sum (hl : 3*2^(k+1)*width (k+1) ≤ L) (r : ℕ) :
    (∑ i ∈ range (5*L+r), toBit (encoded code (stream L A s) i)) =
      SubstringSwitch.statistic (setting s) := by
  rw [encoded_sum,stream,base_sum _ _ _ _ hl,flag_sum]


/-- Choose the largest fitting positive word length `k+1`. The two
inequalities suffice to bound the size and degree in the final theorem. -/
theorem stage_choice (n : ℕ) (hn : 1680 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ 15*(4*(k+1)+2)*2^(k+1) ≤ n ∧
      n < 15*(4*((k+1)+1)+2)*2^((k+1)+1) := by
  let P := fun i : ℕ => 15*(4*(i+1)+2)*2^(i+1) ≤ n
  let k := Nat.findGreatest P n
  have hp : P 2 := hn
  have h2 : 2 ≤ n := by omega
  have hk : P k := Nat.findGreatest_spec h2 hp
  refine ⟨k,Nat.le_findGreatest h2 hp,hk,?_⟩
  have hle : 15*(4*(k+1)+2) ≤ n :=
    le_trans (Nat.le_mul_of_pos_right _ (show 0 < 2^(k+1) by positivity)) hk
  have h : ¬ P (k+1) :=
    Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (show k+1 ≤ n by omega)
  exact Nat.lt_of_not_ge h

theorem width_bound (fit : 15*(4*(k+1)+2)*2^(k+1) ≤ n) :
    3*2^(k+1)*width (k+1) ≤ n/5 := by
  rw [Nat.le_div_iff_mul_le (by decide : 0 < 5)]
  apply le_trans _ fit
  unfold width
  exact le_of_eq (by ring)

/-- Parity over all n bits of the padded binary word. -/
theorem word_sum (fit : 15*(4*(k+1)+2)*2^(k+1) ≤ n) :
    (∑ i ∈ range n, toBit (encoded code (stream (n/5) A s) i)) =
      SubstringSwitch.statistic (setting s) := by
  have h := stream_sum A s (width_bound fit) (n%5)
  rw [Nat.div_add_mod] at h
  exact h

theorem word_sign (hk : 1 ≤ k) (fit : 15*(4*(k+1)+2)*2^(k+1) ≤ n) :
    sign (∑ i ∈ range n, toBit (encoded code (stream (n/5) A s) i)) =
      SubstringCrux.parity s := by
  rw [word_sum A s fit,sign_statistic s hk]

theorem word_sign_fin (hk : 1 ≤ k) (fit : 15*(4*(k+1)+2)*2^(k+1) ≤ n) :
    sign (∑ i : Fin n, toBit (encoded code (stream (n/5) A s) i.val)) =
      SubstringCrux.parity s := by
  rw [Fin.sum_univ_eq_sum_range (fun j => toBit (encoded code (stream (n/5) A s) j)) n,word_sign A s hk fit]

end Theory.SubstringWord
