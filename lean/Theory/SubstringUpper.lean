module
public import Theory.SubstringQuantum

/-!
# Linear reconstruction from ordinary substring queries

Starting with a one-bit substring, try both right extensions. If both
fail, every occurrence ends at the right edge and we can prepend one
bit per query. For a nonempty hidden word the first bit of the working
substring costs one query since the two one-bit words cannot both be
absent. The resulting decision tree has depth at most 2n, even counting
inconsistent answer arrays. The empty hidden word needs no queries.

The decision tree gives a polynomial computing any Boolean function of
the reconstructed word. We also compile the tree into a finite quantum
procedure, measuring the answer after each query.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringUpper

open Finset MvPolynomial SubstringParity SubstringQuantum
open scoped Classical

variable {I O : Type*} {n k t : ℕ}

/-- A deterministic binary decision tree. The first continuation of a
branch follows a true answer. -/
inductive Tree (I O : Type*) where
  | leaf (out : O)
  | branch (q : I) (yes no : Tree I O)

namespace Tree

def run (y : I → Bool) : Tree I O → O
  | leaf out => out
  | branch q yes no => if y q then yes.run y else no.run y

def depth : Tree I O → ℕ
  | leaf _ => 0
  | branch _ yes no => max yes.depth no.depth + 1

theorem degree (D : Tree I O) (f : O → ℝ) :
    RealDegree D.depth (fun y => f (D.run y)) := by
  induction D with
  | leaf out => exact RealDegree.const _ (f out)
  | branch q yes no ihy ihn =>
    simp only [depth, run, apply_ite f]
    exact RealDegree.select q (ihy.mono (le_max_left _ _)) (ihn.mono (le_max_right _ _))

end Tree

abbrev Word (k : ℕ) := Fin k → Bool
abbrev Search (n : ℕ) := Tree (Question n) (Word n)

def question (u : Word k) (h : k ≤ n) : Question n := ⟨⟨k, by omega⟩, u⟩

/-- A particular match starting at i, with zero-based indexing. -/
def Hit (x : Word n) (u : Word k) (i : ℕ) : Prop :=
  ∃ h : i + k ≤ n, ∀ j : Fin k, x ⟨i + j.val, by omega⟩ = u j

def Occurs (x : Word n) (u : Word k) : Prop := ∃ i, Hit x u i

/-- An occurrence exists and every occurrence ends at the right edge. -/
def Pinned (x : Word n) (u : Word k) : Prop :=
  Occurs x u ∧ ∀ i, Hit x u i → i + k = n

theorem oracle_question (x : Word n) (u : Word k) (h : k ≤ n) :
    oracle x (question u h) = true ↔ Occurs x u := by
  unfold oracle
  exact decide_eq_true_iff

def append (u : Word k) (b : Bool) : Word (k+1) := Fin.snoc u b

def prepend (b : Bool) (u : Word k) : Word (k+1) := Fin.cons b u

variable {x : Word n} {u : Word k} {i : ℕ} {b : Bool}

theorem Hit.extend (m : Hit x u i) (h : i + k < n) :
    Occurs x (append u (x ⟨i+k,h⟩)) := by
  obtain ⟨_, eq⟩ := m
  refine ⟨i, by omega, fun j => ?_⟩
  cases j using Fin.lastCases with
  | last =>
    rw [append, Fin.snoc_last]
    rfl
  | cast j =>
    rw [append, Fin.snoc_castSucc]
    exact eq j

/-- A failed pair of right extensions rules out every earlier endpoint. -/
theorem pin (ok : Occurs x u) (fail₀ : ¬ Occurs x (append u false))
    (fail₁ : ¬ Occurs x (append u true)) : Pinned x u := by
  refine ⟨ok, fun i m => ?_⟩
  have hi := m.choose
  by_contra h
  have lt : i + k < n := by omega
  have longer := m.extend lt
  cases hbit : x ⟨i+k,lt⟩ <;> rw [hbit] at longer <;> contradiction

theorem Hit.drop (m : Hit x (prepend b u) i) : Hit x u (i+1) := by
  obtain ⟨h,eq⟩ := m
  refine ⟨by omega, fun j => ?_⟩
  have hx := eq j.succ
  rw [prepend, Fin.cons_succ] at hx
  convert hx using 2
  exact Fin.ext (by simp only [Fin.val_succ]; omega)

/-- Every occurrence of the longer substring puts the previous one
at its unique possible position. -/
theorem Pinned.preserve (pin : Pinned x u) (ok : Occurs x (prepend b u)) :
    Pinned x (prepend b u) := by
  refine ⟨ok, fun i m => ?_⟩
  have := pin.2 _ m.drop
  omega

theorem Pinned.extend (pin : Pinned x u) (h : k < n) : ∃ b, Occurs x (prepend b u) := by
  obtain ⟨i,m⟩ := pin.1
  have endAt := pin.2 i m
  cases i with
  | zero => omega
  | succ i =>
    obtain ⟨_,eq⟩ := m
    refine ⟨x ⟨i,by omega⟩, i, by omega, fun j => ?_⟩
    cases j using Fin.cases with
    | zero =>
      rw [prepend, Fin.cons_zero]
      rfl
    | succ j =>
      rw [prepend, Fin.cons_succ]
      convert eq j using 2
      exact Fin.ext (by simp only [Fin.val_succ]; omega)

theorem Pinned.other (pin : Pinned x u) (h : k < n) (fail : ¬ Occurs x (prepend false u)) :
    Occurs x (prepend true u) := by
  obtain ⟨b,ok⟩ := pin.extend h
  cases b
  · contradiction
  · exact ok

/-- Change only the length proof when returning the full word. -/
def finish (u : Word k) (h : k = n) : Word n := fun j => u ⟨j.val, by omega⟩

theorem Occurs.full (ok : Occurs x u) (h : k = n) : finish u h = x := by
  obtain ⟨i,hi,eq⟩ := ok
  obtain rfl : i = 0 := by omega
  funext j
  exact (eq ⟨j.val, by omega⟩).symm.trans (congrArg x (Fin.ext (Nat.zero_add j.val)))

/-- Once pinned, test a single left extension at each step.
The counter t is the number of bits still missing. -/
def growLeft : (t k : ℕ) → Word k → k + t = n → Search n
  | 0, _, u, h => .leaf (finish u h)
  | t+1, k, u, _ =>
    .branch (question (prepend false u) (by omega))
      (growLeft t (k+1) (prepend false u) (by omega))
      (growLeft t (k+1) (prepend true u) (by omega))

theorem growLeft_correct (pin : Pinned x u) (h : k + t = n) :
    (growLeft t k u h).run (oracle x) = x := by
  induction t generalizing k with
  | zero =>
    rw [growLeft, Tree.run]
    exact pin.1.full h
  | succ t ih =>
    rw [growLeft, Tree.run]
    simp only [oracle_question]
    split
    · rename_i ok
      exact ih (pin.preserve ok) _
    · rename_i fail
      exact ih (pin.preserve (pin.other (by omega) fail)) _

theorem growLeft_depth (u : Word k) (h : k + t = n) : (growLeft t k u h).depth = t := by
  induction t generalizing k with
  | zero => rw [growLeft, Tree.depth]
  | succ t ih => rw [growLeft, Tree.depth, ih, ih, max_self]

/-- Test both right extensions if necessary. A pair of failures switches
to the left phase with exactly the same number of missing bits. -/
def growRight : (t k : ℕ) → Word k → k + t = n → Search n
  | 0, _, u, h => .leaf (finish u h)
  | t+1, k, u, h =>
    .branch (question (append u false) (by omega))
      (growRight t (k+1) (append u false) (by omega))
      (.branch (question (append u true) (by omega))
        (growRight t (k+1) (append u true) (by omega))
        (growLeft (t+1) k u h))

theorem growRight_correct (ok : Occurs x u) (h : k + t = n) :
    (growRight t k u h).run (oracle x) = x := by
  induction t generalizing k with
  | zero =>
    rw [growRight, Tree.run]
    exact ok.full h
  | succ t ih =>
    rw [growRight, Tree.run, Tree.run]
    simp only [oracle_question]
    split
    · rename_i yes
      exact ih yes _
    · rename_i fail₀
      split
      · rename_i yes
        exact ih yes _
      · rename_i fail₁
        exact growLeft_correct (pin ok fail₀ fail₁) h

theorem growRight_depth (u : Word k) (h : k + t = n) : (growRight t k u h).depth ≤ 2*t + 1 := by
  induction t generalizing k with
  | zero => rw [growRight, Tree.depth]; omega
  | succ t ih =>
    rw [growRight, Tree.depth, Tree.depth, growLeft_depth]
    have h₀ := ih (append u false) (by omega)
    have h₁ := ih (append u true) (by omega)
    omega

def singleton (b : Bool) : Word 1 := fun _ => b

theorem singleton_exists (x : Word (n+1)) :
    Occurs x (singleton false) ∨ Occurs x (singleton true) := by
  have first : Occurs x (singleton (x 0)) := by
    refine ⟨0, by omega, fun j => ?_⟩
    exact congrArg x (Fin.ext (by simp only [Fin.val_zero]; omega))
  cases hb : x 0 <;> rw [hb] at first
  · exact .inl first
  · exact .inr first

/-- For a nonempty word, testing just the one-bit word 0 supplies
a known substring. Its location is never queried. -/
def reconstruct : (n : ℕ) → Search n
  | 0 => .leaf Fin.elim0
  | n+1 =>
    .branch (question (singleton false) (by omega))
      (growRight n 1 (singleton false) (by omega))
      (growRight n 1 (singleton true) (by omega))

theorem reconstruct_correct (x : Word n) : (reconstruct n).run (oracle x) = x := by
  cases n with
  | zero =>
    funext j
    exact Fin.elim0 j
  | succ n =>
    rw [reconstruct, Tree.run]
    simp only [oracle_question]
    split
    · rename_i yes
      exact growRight_correct yes _
    · rename_i fail
      exact growRight_correct ((singleton_exists x).resolve_left fail) _

theorem reconstruct_depth (n : ℕ) : (reconstruct n).depth ≤ 2*n := by
  cases n with
  | zero => rw [reconstruct, Tree.depth]
  | succ n =>
    rw [reconstruct, Tree.depth]
    have h₀ := growRight_depth (n := n+1) (t := n) (singleton false) (by omega)
    have h₁ := growRight_depth (n := n+1) (t := n) (singleton true) (by omega)
    omega

/-- Every real-valued readout of the reconstructed word is interpolated
on the entire answer cube. In particular the polynomial has no other
values off the substring promise. -/
theorem readout (f : Word n → ℝ) :
    ∃ P : MvPolynomial (Question n) ℝ, P.totalDegree ≤ 2*n ∧
      (∀ y, atBits P y = f ((reconstruct n).run y)) ∧
      (∀ x, atBits P (oracle x) = f x) := by
  obtain ⟨P, d, h⟩ := (reconstruct n).degree f
  exact ⟨P, d.trans (reconstruct_depth n), h, fun x => (h _).trans (congrArg f (reconstruct_correct x))⟩

/-- An exact parity polynomial, Boolean even on inconsistent answers. -/
theorem parity (n : ℕ) :
    ∃ P : MvPolynomial (Question n) ℝ, P.totalDegree ≤ 2*n ∧
      (∀ y, atBits P y = 0 ∨ atBits P y = 1) ∧
      (∀ x, atBits P (oracle x) = odd x) := by
  obtain ⟨P,d,h,ok⟩ := readout (n := n) odd
  refine ⟨P,d,fun y => ?_,ok⟩
  rw [h, odd_eq_bit]
  split <;> simp

namespace Compile

variable {W : Type*} [Fintype I] [Fintype W]

/-- Permuting a basis can move a known register state to any new query. -/
def permute (σ : Equiv.Perm (Register I W)) : Gate I W :=
  fun i j => if σ i = j then 1 else 0

theorem act_permute (σ : Equiv.Perm (Register I W)) (v : State I W) :
    act (permute σ) v = v ∘ σ := by
  funext i
  simp [act, permute, ite_mul]

theorem mass_permute (σ : Equiv.Perm (Register I W)) (v : State I W) :
    mass (act (permute σ) v) = mass v := by
  rw [act_permute]
  exact Equiv.sum_comp σ (fun i => Complex.normSq (v i))

theorem act_swap (a b : Register I W) :
    act (permute (Equiv.swap a b)) (ket a) = ket b := by
  rw [act_permute]
  funext i
  have h : Equiv.swap a b i = a ↔ i = b := by
    constructor
    · exact fun e => (Equiv.swap a b).injective (e.trans (Equiv.swap_apply_right a b).symm)
    · rintro rfl
      exact Equiv.swap_apply_right _ _
  simp only [Function.comp_apply, ket, h]

theorem prob_zero (p : Procedure I W O t) (y : I → Bool) (E : O → Prop) :
    p.prob 0 y E = 0 := by
  simpa using p.prob_smul 0 0 y E

/-- A projective measurement of a basis vector follows exactly one branch. -/
theorem prob_measure_ket {R : Type} [Fintype R] (label : Register I W → R)
    (later : R → Procedure I W O t) (a : Register I W) (y : I → Bool) (E : O → Prop) :
    (Procedure.step (Instrument.measurement label) later).prob (ket a) y E =
      (later (label a)).prob (ket a) y E := by
  rw [Procedure.prob_measurement, sum_eq_single_of_mem (label a) (mem_univ _)]
  · have h : (fun i => if label i = label a then ket a i else 0) = ket a := by
      funext i
      by_cases hi : i = a <;> simp [ket, hi]
    rw [h]
  · intro r _ hr
    have h : (fun i => if label i = r then ket a i else 0) = (0 : State I W) := by
      funext i
      by_cases hi : i = a <;> simp [ket, hi, Ne.symm hr]
    rw [h, prob_zero]

/-- Exchange the known basis vector with the next query having a zero
target, use one oracle call and measure the target. -/
def node (a : Register I W) (q : I) (later : Bool → Procedure I W O t) :
    Procedure I W O (t+1) :=
  let σ := Equiv.swap a (q,false,a.2.2)
  .unitary (permute σ) (mass_permute σ)
    (.ask (.step (Instrument.measurement fun i => i.2.1) later))

theorem prob_node (a : Register I W) (q : I) (later : Bool → Procedure I W O t)
    (y : I → Bool) (E : O → Prop) :
    (node a q later).prob (ket a) y E =
      (later (y q)).prob (ket (q,y q,a.2.2)) y E := by
  have h : SubstringQuantum.flip y (q,false,a.2.2) = (q,y q,a.2.2) := by
    cases hy : y q <;> simp [SubstringQuantum.flip, hy]
  unfold node
  rw [Procedure.prob_unitary, act_swap, Procedure.prob, query_ket, h, prob_measure_ket]

end Compile

namespace Tree

variable {W : Type*} [Fintype I] [Fintype W]

/-- The classical history is stored in the branch of the procedure,
so the quantum workspace may consist of a single basis state. -/
def compile (D : Tree I O) (a : Register I W) {t : ℕ} (h : D.depth ≤ t) :
    Procedure I W O t :=
  match D, t, h with
  | leaf out, _, _ => .halt (fun _ => out)
  | branch _ _ _, 0, bad => False.elim (by rw [depth] at bad; omega)
  | branch q yes no, t+1, bound =>
    Compile.node a q (fun b =>
      if b then yes.compile (q,true,a.2.2) (t := t) (by rw [depth] at bound; omega)
      else no.compile (q,false,a.2.2) (t := t) (by rw [depth] at bound; omega))
termination_by structural D

/-- The compiler preserves every output event on every answer array. -/
theorem prob_compile (D : Tree I O) (a : Register I W) (h : D.depth ≤ t)
    (y : I → Bool) (E : O → Prop) :
    (D.compile a h).prob (ket a) y E = if E (D.run y) then 1 else 0 := by
  induction D generalizing a t with
  | leaf out => rw [compile, Procedure.prob_halt_ket, run]
  | branch q yes no ihy ihn =>
    cases t with
    | zero => rw [depth] at h; omega
    | succ t =>
      rw [compile, Compile.prob_node, run]
      cases y q
      · exact ihn _ _
      · exact ihy _ _

end Tree

def initial (n : ℕ) : Register (Question n) Unit :=
  (question (k := 0) Fin.elim0 (Nat.zero_le n), false, ())

def quantum (n : ℕ) : Procedure (Question n) Unit (Word n) (2*n) :=
  (reconstruct n).compile (initial n) (reconstruct_depth n)

theorem quantum_correct (x : Word n) (E : Word n → Prop) :
    (quantum n).prob (ket (initial n)) (oracle x) E = if E x then 1 else 0 := by
  rw [quantum, Tree.prob_compile, reconstruct_correct]

/-- A single normalized initial state and procedure of budget 2n achieve
success probability one for both reconstruction and parity. -/
theorem quantum_exact (n : ℕ) :
    ∃ (p : Procedure (Question n) Unit (Word n) (2*n)) (v : State (Question n) Unit),
      mass v = 1 ∧ ∀ x,
        p.prob v (oracle x) (fun a => a = x) = 1 ∧
        p.prob v (oracle x) (fun a => oddBit a = oddBit x) = 1 := by
  refine ⟨quantum n, ket (initial n), mass_ket _, fun x => ?_⟩
  simp [quantum_correct]

end Theory.SubstringUpper
