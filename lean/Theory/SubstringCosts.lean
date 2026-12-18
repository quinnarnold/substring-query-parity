module
public import Theory.SubstringUpper
public import Theory.SubstringPairs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Optimum costs for deciding parity and for reconstructing the word

Any target from which parity can be read has the same linear bounds.
The oracle, tree, instrument, polynomial and worst-case conventions are
those of the main substring theorem. A classical mixture may use any
finite probability distribution. We implement this distribution as a
single complete instrument for the quantum comparison. Its acceptance
probability has the smaller degree bound given by the tree depth.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringCosts

open Finset SubstringParity SubstringUpper SubstringQuantum

open scoped Classical

variable {n t : ℕ} {γ c : ℝ} {O A R : Type}

/-- Admissible degrees, with the range condition on every Boolean array. -/
def degrees (n : ℕ) (γ : ℝ) : Set ℕ := {d | ∃ p : MvPolynomial (Question n) ℝ,
  p.totalDegree ≤ d ∧
  (∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1 + (1/2-γ)) ∧
  ∀ x, |atBits p (oracle x) - odd x| ≤ 1/2-γ}

def Reads (f : Word n → O) : Prop := ∃ h : O → Bool, ∀ x, h (f x) = oddBit x

theorem parity_reads (n : ℕ) : Reads (n := n) oddBit := ⟨id,fun _ => rfl⟩

theorem word_reads (n : ℕ) : Reads (n := n) id := ⟨oddBit,fun _ => rfl⟩

def deterministic (f : Word n → O) : Set ℕ := {t |
  ∃ (A : Type) (D : Tree (Question n) A) (out : A → O),
    D.depth ≤ t ∧ ∀ x, out (D.run (oracle x)) = f x}

def randomized (f : Word n → O) (γ : ℝ) : Set ℕ := {t |
  ∃ (A R : Type) (_ : Fintype R) (w : R → ℝ)
      (D : R → Tree (Question n) A) (out : A → O),
    (∀ r, 0 ≤ w r) ∧ ∑ r, w r = 1 ∧ (∀ r, (D r).depth ≤ t) ∧
    ∀ x, 1/2 + γ ≤ ∑ r, if out ((D r).run (oracle x)) = f x then w r else 0}

def quantum (f : Word n → O) (γ : ℝ) : Set ℕ := {t |
  ∃ (A W : Type) (_ : Fintype W) (p : Procedure (Question n) W A t)
      (v : State (Question n) W) (out : A → O),
    mass v = 1 ∧ ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun a => out a = f x)}

theorem exact_degree (n : ℕ) (half : γ ≤ 1/2) : 2*n ∈ degrees n γ := by
  obtain ⟨p,d,H,ok⟩ := SubstringUpper.parity n
  refine ⟨p,d,fun y => ?_,fun x => ?_⟩
  · rcases H y with h|h <;> constructor <;> linarith
  · rw [ok,sub_self,abs_zero]
    linarith

theorem exact_tree (f : Word n → O) : 2*n ∈ deterministic f :=
  ⟨Word n,reconstruct n,f,reconstruct_depth n,fun x => congrArg f (reconstruct_correct x)⟩

variable {f : Word n → O}

theorem random_of_exact (half : γ ≤ 1/2) (h : t ∈ deterministic f) :
    t ∈ randomized f γ := by
  obtain ⟨A,D,out,d,ok⟩ := h
  refine ⟨A,Unit,inferInstance,fun _ => 1,fun _ => D,out,fun _ => zero_le_one,by simp,
    fun _ => d,fun x => ?_⟩
  simp only [ok,↓reduceIte,Fintype.sum_unique]
  linarith

section Toss

variable [Fintype R] {w : R → ℝ}

/-- A diagonal Kraus operator for one atom of an arbitrary coin. -/
def gate (n : ℕ) (x : ℝ) : Gate (Question n) Unit :=
  fun i j => if i = j then (Real.sqrt x : ℂ) else 0

theorem act_gate (x : ℝ) (v : State (Question n) Unit) :
    act (gate n x) v = (Real.sqrt x : ℂ) • v := by
  funext i
  simp [act,gate,ite_mul]

def toss (n : ℕ) (hw : ∀ r, 0 ≤ w r) (one : ∑ r, w r = 1) :
    Instrument (Question n) Unit R where
  op r := gate n (w r)
  complete v := by
    simp only [act_gate,mass_smul,Complex.normSq_ofReal,Real.mul_self_sqrt (hw _)]
    rw [← Finset.sum_mul,one,one_mul]

def mixture (hw : ∀ r, 0 ≤ w r) (one : ∑ r, w r = 1)
    {D : R → Tree (Question n) A} (d : ∀ r, (D r).depth ≤ t) :
    Procedure (Question n) Unit A t :=
  .step (toss n hw one) (fun r => (D r).compile (initial n) (d r))

theorem prob_mixture (hw : ∀ r, 0 ≤ w r) (one : ∑ r, w r = 1)
    {D : R → Tree (Question n) A} (d : ∀ r, (D r).depth ≤ t)
    (y : Question n → Bool) (E : A → Prop) :
    (mixture hw one d).prob (ket (initial n)) y E =
      ∑ r, if E ((D r).run y) then w r else 0 := by
  rw [mixture,Procedure.prob]
  refine sum_congr rfl fun r _ => ?_
  change ((D r).compile (initial n) _).prob (act (gate n (w r)) _) _ _ = _
  rw [act_gate,Procedure.prob_smul,Complex.normSq_ofReal,Real.mul_self_sqrt (hw r),
    Tree.prob_compile]
  split <;> simp

theorem degree_mixture (hw : ∀ r, 0 ≤ w r) (one : ∑ r, w r = 1)
    {D : R → Tree (Question n) A} (d : ∀ r, (D r).depth ≤ t) (E : A → Prop) :
    RealDegree t (fun y => (mixture hw one d).prob (ket (initial n)) y E) := by
  simp only [prob_mixture]
  exact RealDegree.sum univ (fun r y => if E ((D r).run y) then w r else 0)
    (fun r => ((D r).degree (fun z => if E z then w r else 0)).mono (d r))

end Toss

theorem quantum_of_random (h : t ∈ randomized f γ) : t ∈ quantum f γ := by
  obtain ⟨A,R,inst,w,D,out,hw,one,d,s⟩ := h
  refine ⟨A,Unit,inferInstance,mixture hw one d,ket (initial n),out,mass_ket _,fun x => ?_⟩
  rw [prob_mixture]
  exact s x

theorem event_degree {W : Type} [Fintype W] {k : ℕ} (half : γ ≤ 1/2) (reads : Reads f)
    (p : Procedure (Question n) W A t) (v : State (Question n) W) (out : A → O)
    (unit : mass v = 1) (ok : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun a => out a = f x))
    (repr : ∀ E, RealDegree k (fun y => p.prob v y E)) :
    k ∈ degrees n γ := by
  obtain ⟨g,hg⟩ := reads
  have success (x) : 1/2 + γ ≤ p.prob v (oracle x) (fun a => g (out a) = oddBit x) := by
    refine (ok x).trans (p.prob_mono v _ (fun a ha => ?_))
    exact (congrArg g ha).trans (hg x)
  obtain ⟨P,deg,eq⟩ := repr (fun a => g (out a) = true)
  refine ⟨P,deg,fun y => ?_,fun x => ?_⟩
  · rw [eq]
    have lo := p.prob_nonneg v y (fun a => g (out a) = true)
    have hi := p.prob_le v y (fun a => g (out a) = true)
    rw [unit] at hi
    constructor <;> linarith
  · rw [eq]
    exact parity_approx p v unit (fun a => g (out a)) success x

theorem randomized_degree (half : γ ≤ 1/2) (reads : Reads f) (h : t ∈ randomized f γ) :
    t ∈ degrees n γ := by
  obtain ⟨A,R,inst,w,D,out,hw,one,d,s⟩ := h
  apply event_degree half reads (mixture hw one d) (ket (initial n)) out (mass_ket _) _
    (degree_mixture hw one d)
  intro x
  rw [prob_mixture]
  exact s x

theorem quantum_degree (half : γ ≤ 1/2) (reads : Reads f) (h : t ∈ quantum f γ) :
    2*t ∈ degrees n γ := by
  obtain ⟨A,W,inst,p,v,out,hv,s⟩ := h
  apply event_degree half reads p v out hv s
  intro E
  obtain ⟨P,deg,eq,_⟩ := p.acceptance v hv E
  exact ⟨P,deg,eq⟩


/-- The four actual minima, all for the same hidden length and advantage.
Only the parity polynomial degree is used, even when f asks for more. -/
structure Bounds (f : Word n → O) (γ c : ℝ) : Prop where
  degree_min : IsLeast (degrees n γ) (sInf (degrees n γ))
  quantum_min : IsLeast (quantum f γ) (sInf (quantum f γ))
  random_min : IsLeast (randomized f γ) (sInf (randomized f γ))
  exact_min : IsLeast (deterministic f) (sInf (deterministic f))
  comparison :
    sInf (degrees n γ) ≤ 2*sInf (quantum f γ) ∧
    sInf (degrees n γ) ≤ sInf (randomized f γ) ∧
    sInf (quantum f γ) ≤ sInf (randomized f γ) ∧
    sInf (randomized f γ) ≤ sInf (deterministic f)
  degree : c*n < ((sInf (degrees n γ) : ℕ) : ℝ) ∧ sInf (degrees n γ) ≤ 2*n
  adaptive : c*n / 2 < ((sInf (quantum f γ) : ℕ) : ℝ) ∧ sInf (quantum f γ) ≤ 2*n
  coins : c*n < ((sInf (randomized f γ) : ℕ) : ℝ) ∧ sInf (randomized f γ) ≤ 2*n
  exact_cost : c*n < ((sInf (deterministic f) : ℕ) : ℝ) ∧ sInf (deterministic f) ≤ 2*n

theorem least {s : Set ℕ} (h : t ∈ s) : IsLeast s (sInf s) :=
  ⟨Nat.sInf_mem ⟨_,h⟩,fun _ hm => Nat.sInf_le hm⟩

theorem compare (half : γ ≤ 1/2) (reads : Reads f)
    (lower : ∀ p : MvPolynomial (Question n) ℝ,
       (∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1 + (1/2-γ)) →
       (∀ x, |atBits p (oracle x) - odd x| ≤ 1/2-γ) →
       c*n < (p.totalDegree : ℝ)) : Bounds f γ c := by
  have P := least (exact_degree n half)
  have D := least (exact_tree f)
  have R := least (random_of_exact half D.1)
  have Q := least (quantum_of_random R.1)
  have pr := P.2 (randomized_degree half reads R.1)
  have pq := P.2 (quantum_degree half reads Q.1)
  have qr := Q.2 (quantum_of_random R.1)
  have rd := R.2 (random_of_exact half D.1)
  have de := D.2 (exact_tree f)
  have re := rd.trans de
  obtain ⟨p,deg,g,h⟩ := P.1
  have lo := (lower p g h).trans_le (Nat.cast_le.mpr deg)
  have rl := lo.trans_le (Nat.cast_le.mpr pr)
  refine ⟨P,Q,R,D,⟨pq,pr,qr,rd⟩,⟨lo,P.2 (exact_degree n half)⟩,⟨?_,qr.trans re⟩,
    ⟨rl,re⟩,⟨rl.trans_le (Nat.cast_le.mpr rd),de⟩⟩
  have ql := lo.trans_le (Nat.cast_le.mpr pq)
  push_cast at ql
  linarith only [ql]

theorem threshold_iff (n : ℕ) (h : 0 ≤ γ) :
    (2:ℝ)^(-(n:ℝ)/1440) ≤ γ ↔ 1 ≤ γ^1440 * (2:ℝ)^n := by
  have eq : ((2:ℝ)^(-(n:ℝ)/1440))^(1440:ℕ) = (1:ℝ) / 2^n := by
    rw [← Real.rpow_mul_natCast (by norm_num)]
    push_cast
    rw [show -(n:ℝ)/1440*1440 = -n by ring,Real.rpow_neg (by norm_num),
      Real.rpow_natCast,one_div]
  have p := Real.rpow_le_rpow_iff (show 0 ≤ (2:ℝ)^(-(n:ℝ)/1440) by positivity)
    h (show (0:ℝ) < ((1440:ℕ):ℝ) by norm_num)
  rw [Real.rpow_natCast,Real.rpow_natCast,eq,div_le_iff₀ (by positivity)] at p
  exact p.symm

/-- The explicit finite bound with its threshold in exponential form. -/
theorem theorem_one (hn : 1680 ≤ n) (bias : (2:ℝ)^(-(n:ℝ)/1440) ≤ γ)
    (half : γ ≤ 1/2) (reads : Reads f) : Bounds f γ (1/10^8) := by
  have pos : 0 < γ := lt_of_lt_of_le (by positivity) bias
  have adv := (threshold_iff n pos.le).mp bias
  apply compare half reads
  intro p g h
  have b : (n:ℝ) < (10:ℝ)^8 * p.totalDegree := by
    exact_mod_cast SubstringParity.degree hn γ pos half adv p g h
  linarith only [b]

/-- The same comparisons at each fixed exponent below one half. -/
theorem theorem_eight {a : ℝ} (ha : 0 < a) (rate : a < 1/2)
    (hn : SubstringReduction.threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ)
    (half : γ ≤ 1/2) (reads : Reads f) :
    Bounds f γ (SubstringReduction.c a) :=
  compare half reads (SubstringPairs.degree ha rate hn bias half)

end Theory.SubstringCosts
end
end
