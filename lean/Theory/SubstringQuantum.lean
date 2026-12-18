module
public import Theory.SubstringParity
import Mathlib.Tactic.Linarith

/-!
# Quantum queries for the parity and reconstruction of a binary word

The oracle is a bit flip on the target controlled by the answer to a
question in the query register. We allow any finite workspace. Between
queries an operation has finitely many outcomes with complex matrices
whose squared output norms sum to the squared input norm. The continuation
can depend on the outcome. The budget bounds the number of queries on
each branch, including branches that stop early.

Branch amplitudes are unnormalized. Their squared norms already include
the probabilities of reaching the branches. We prove normalization on
every Boolean answer array and construct a real acceptance polynomial of
degree at most twice the query budget. Applying the substring degree
theorem gives lower bounds for deciding parity and for reconstruction.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringQuantum

open Finset MvPolynomial SubstringParity
open scoped Classical

variable {I W O A : Type*} {d e t : ℕ}

/-- A polynomial in the answers, evaluated at Boolean arrays. -/
def RealDegree (d : ℕ) (f : (I → Bool) → ℝ) : Prop :=
  ∃ p : MvPolynomial I ℝ, p.totalDegree ≤ d ∧ ∀ y, atBits p y = f y

namespace RealDegree

variable {f g : (I → Bool) → ℝ}

theorem mono (hf : RealDegree d f) (h : d ≤ e) : RealDegree e f := by
  obtain ⟨p, hp, eq⟩ := hf
  exact ⟨p, hp.trans h, eq⟩

theorem const (d : ℕ) (a : ℝ) : RealDegree (I := I) d (fun _ => a) :=
  ⟨C a, by simp, fun _ => MvPolynomial.eval_C a⟩

theorem bit (i : I) : RealDegree 1 (fun y => if y i then (1 : ℝ) else 0) :=
  ⟨X i, by simp, fun _ => MvPolynomial.eval_X i⟩

theorem add (hf : RealDegree d f) (hg : RealDegree d g) :
    RealDegree d (fun y => f y + g y) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p + q, (totalDegree_add p q).trans (max_le hp hq), fun y => by
    dsimp only
    rw [← ep y, ← eq y]
    simp only [atBits, map_add]⟩

theorem mul (hf : RealDegree d f) (hg : RealDegree e g) :
    RealDegree (d + e) (fun y => f y * g y) := by
  obtain ⟨p, hp, ep⟩ := hf
  obtain ⟨q, hq, eq⟩ := hg
  exact ⟨p * q, (totalDegree_mul p q).trans (Nat.add_le_add hp hq), fun y => by
    dsimp only
    rw [← ep y, ← eq y]
    simp only [atBits, map_mul]⟩

theorem scale (a : ℝ) (hf : RealDegree d f) : RealDegree d (fun y => a * f y) := by
  simpa only [zero_add] using (const 0 a).mul hf

theorem sub (hf : RealDegree d f) (hg : RealDegree d g) :
    RealDegree d (fun y => f y - g y) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum (s : Finset A) (F : A → (I → Bool) → ℝ) (h : ∀ i, RealDegree d (F i)) :
    RealDegree d (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (I := I) d 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

/-- Choosing an incoming coordinate with an answer bit costs one degree. -/
theorem select (i : I) (hf : RealDegree d f) (hg : RealDegree d g) :
    RealDegree (d + 1) (fun y => if y i then f y else g y) := by
  have h := ((hf.sub hg).mul (bit i)).add (hg.mono (Nat.le_succ d))
  have eq : (fun y => (f y - g y) * (if y i then 1 else 0) + g y) =
      (fun y => if y i then f y else g y) := by
    funext y
    cases y i <;> simp
  exact eq ▸ h

end RealDegree

/-- Real and imaginary parts of an amplitude each have a real polynomial. -/
def ComplexDegree (d : ℕ) (f : (I → Bool) → ℂ) : Prop :=
  RealDegree d (fun y => (f y).re) ∧ RealDegree d (fun y => (f y).im)

namespace ComplexDegree

variable {f g : (I → Bool) → ℂ}

theorem const (d : ℕ) (a : ℂ) : ComplexDegree (I := I) d (fun _ => a) :=
  ⟨RealDegree.const d a.re, RealDegree.const d a.im⟩

theorem add (hf : ComplexDegree d f) (hg : ComplexDegree d g) :
    ComplexDegree d (fun y => f y + g y) :=
  ⟨hf.1.add hg.1, hf.2.add hg.2⟩

theorem scale (a : ℂ) (hf : ComplexDegree d f) :
    ComplexDegree d (fun y => a * f y) := by
  simp only [ComplexDegree, Complex.mul_re, Complex.mul_im]
  exact ⟨(hf.1.scale a.re).sub (hf.2.scale a.im),
         (hf.2.scale a.re).add (hf.1.scale a.im)⟩

theorem sum (s : Finset A) (F : A → (I → Bool) → ℂ) (h : ∀ i, ComplexDegree d (F i)) :
    ComplexDegree d (fun y => ∑ i ∈ s, F i y) := by
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using (const (I := I) d 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i).add ih

theorem select (i : I) (hf : ComplexDegree d f) (hg : ComplexDegree d g) :
    ComplexDegree (d + 1) (fun y => if y i then f y else g y) := by
  simp only [ComplexDegree, apply_ite Complex.re, apply_ite Complex.im]
  exact ⟨RealDegree.select i hf.1 hg.1, RealDegree.select i hf.2 hg.2⟩

theorem normSq (hf : ComplexDegree d f) :
    RealDegree (2 * d) (fun y => Complex.normSq (f y)) := by
  simp only [Complex.normSq_apply, two_mul]
  exact (hf.1.mul hf.1).add (hf.2.mul hf.2)

end ComplexDegree

/-- Computational basis, consisting of the question, target and workspace. -/
abbrev Register (I W : Type*) := I × Bool × W

abbrev State (I W : Type*) := Register I W → ℂ
abbrev Gate (I W : Type*) := Register I W → Register I W → ℂ

/-- This changes the target bit by XOR with the answer. -/
def flip (y : I → Bool) (a : Register I W) : Register I W :=
  if y a.1 then (a.1, !a.2.1, a.2.2) else a

theorem flip_involutive (y : I → Bool) : Function.Involutive (flip (W := W) y) := by
  rintro ⟨i,b,w⟩
  cases hy : y i <;> simp [flip, hy]

/-- On amplitudes the inverse permutation acts, here the very same flip. -/
def query (y : I → Bool) (v : State I W) : State I W := fun a => v (flip y a)

/-- The hypothesis for induction along an unnormalized branch. -/
def Amplitudes (d : ℕ) (v : (I → Bool) → State I W) : Prop :=
  ∀ a, ComplexDegree d (fun y => v y a)

theorem Amplitudes.query {v : (I → Bool) → State I W} (hv : Amplitudes d v) :
    Amplitudes (d + 1) (fun y => query y (v y)) := by
  rintro ⟨i,b,w⟩
  simp only [SubstringQuantum.query, flip, apply_ite]
  exact ComplexDegree.select i (hv (i, !b, w)) (hv (i, b, w))

/-- Standard basis vector at a register value. -/
def ket (a : Register I W) : State I W := fun b => if b = a then 1 else 0

theorem query_ket (y : I → Bool) (a : Register I W) : query y (ket a) = ket (flip y a) := by
  funext b
  simp only [query, ket, (flip_involutive y).eq_iff]

variable [Fintype I] [Fintype W]

/-- Total probability weight, the squared Euclidean norm. -/
def mass (v : State I W) : ℝ := ∑ i, Complex.normSq (v i)

theorem mass_ket (a : Register I W) : mass (ket a) = 1 := by
  simp [mass, ket, apply_ite Complex.normSq]

theorem mass_query (y : I → Bool) (v : State I W) : mass (query y v) = mass v :=
  Equiv.sum_comp ((flip_involutive y).toPerm (flip y)) (fun i => Complex.normSq (v i))

theorem mass_nonneg (v : State I W) : 0 ≤ mass v :=
  sum_nonneg fun i _ => Complex.normSq_nonneg (v i)

theorem mass_smul (c : ℂ) (v : State I W) :
    mass (c • v) = Complex.normSq c * mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sum]

/-- The normalized state of a positive-weight branch. The zero vector
is used on null branches and receives zero probability. -/
def normalize (v : State I W) : State I W := (Real.sqrt (mass v) : ℂ)⁻¹ • v

theorem mass_normalize (v : State I W) (h : 0 < mass v) : mass (normalize v) = 1 := by
  rw [normalize, mass_smul, Complex.normSq_inv, Complex.normSq_ofReal,
      Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']

/-- An input-independent complex matrix applied to the amplitude vector. -/
def act (K : Gate I W) (v : State I W) : State I W := fun i => ∑ j, K i j * v j

theorem act_smul (K : Gate I W) (c : ℂ) (v : State I W) : act K (c • v) = c • act K v := by
  funext i
  simp only [act, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Amplitudes.act (K : Gate I W) {v : (I → Bool) → State I W} (hv : Amplitudes d v) :
    Amplitudes d (fun y => act K (v y)) :=
  fun i => ComplexDegree.sum univ (fun j y => K i j * v y j) (fun j => (hv j).scale (K i j))

/-- An outcome-labelled family of Kraus operators. The completeness
condition is imposed on all complex vectors, including unnormalized ones.
Several outcomes may have the same continuation. -/
structure Instrument (I W R : Type*) [Fintype I] [Fintype W] [Fintype R] where
  op : R → Gate I W
  complete : ∀ v : State I W, ∑ r, mass (act (op r) v) = mass v

namespace Instrument

open scoped ComplexConjugate

variable {R : Type*} [Fintype R]

/-- The usual Kraus identity ∑ᵣ Kᵣ† Kᵣ = I suffices for completeness.
In particular one square matrix with orthonormal columns is allowed. -/
theorem complete_of_columns (K : R → Gate I W)
    (gram : ∀ j k, ∑ r, ∑ i, conj (K r i j) * K r i k = if j = k then 1 else 0)
    (v : State I W) : ∑ r, mass (act (K r) v) = mass v := by
  have norm (z : ℂ) : (Complex.normSq z : ℂ) = conj z * z := by
    rw [mul_comm, Complex.mul_conj]
  have row (r i) : (Complex.normSq (act (K r) v i) : ℂ) =
      ∑ j, ∑ k, (conj (K r i j) * K r i k) * (conj (v j) * v k) := by
    rw [norm]
    simp only [act, map_sum, map_mul]
    rw [sum_mul]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  apply Complex.ofReal_injective
  simp only [mass, Complex.ofReal_sum, row]
  rw [← Fintype.sum_prod_type', sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  have pair (k) : (∑ i : R × Register I W, conj (K i.1 i.2 j) * K i.1 i.2 k) =
      if j = k then 1 else 0 := by
    rw [Fintype.sum_prod_type]
    exact gram j k
  simp [← sum_mul, pair, ite_mul, norm]

/-- Measurement in the computational basis with outcomes grouped by a
label. Components in distinct outcome subspaces are separated. -/
def projector (label : Register I W → R) (r : R) : Gate I W :=
  fun i j => if i = j then (if label i = r then 1 else 0) else 0

omit [Fintype R] in
theorem act_projector (label : Register I W → R) (r : R) (v : State I W) (i : Register I W) :
    act (projector label r) v i = if label i = r then v i else 0 := by
  simp [act, projector, ite_mul]

def measurement (label : Register I W → R) : Instrument I W R where
  op := projector label
  complete v := by
    unfold mass
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [act_projector, apply_ite Complex.normSq]

end Instrument

universe u v w

/-- A finite adaptive procedure with at most t queries on each branch.
The halt instruction reads the computational basis and returns its label.
A step may choose a different continuation for each measurement outcome.
All operations and labels are fixed before the array is provided. -/
inductive Procedure (I : Type u) (W : Type v) (O : Type w) [Fintype I] [Fintype W] :
    ℕ → Type (max u v w 1) where
  | halt {t : ℕ} (out : Register I W → O) : Procedure I W O t
  | ask {t : ℕ} (later : Procedure I W O t) : Procedure I W O (t + 1)
  | step {t : ℕ} {R : Type} [Fintype R] (J : Instrument I W R)
      (later : R → Procedure I W O t) : Procedure I W O t

namespace Procedure

/-- Probability weight of returning a label in the event E. -/
def prob {t : ℕ} (p : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) : ℝ :=
  match p with
  | halt out => ∑ i, if E (out i) then Complex.normSq (v i) else 0
  | ask later => later.prob (query y v) y E
  | step J later => ∑ r, (later r).prob (act (J.op r) v) y E

/-- A unitary operation is a one-outcome step. -/
def unitary (U : Gate I W) (h : ∀ v, mass (act U v) = mass v)
    (later : Procedure I W O t) : Procedure I W O t :=
  step (R := Unit) ⟨fun _ => U, fun v => by simpa using h v⟩ (fun _ => later)

theorem prob_unitary (U : Gate I W) (h : ∀ v, mass (act U v) = mass v)
    (later : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    (unitary U h later).prob v y E = later.prob (act U v) y E := by
  rw [unitary, prob]
  simp

theorem prob_halt_ket (out : Register I W → O) (a : Register I W)
    (y : I → Bool) (E : O → Prop) :
    (halt (t := t) out).prob (ket a) y E = if E (out a) then 1 else 0 := by
  rw [prob, sum_eq_single_of_mem a (mem_univ _)]
  · simp [ket]
  · intro b _ h
    simp [ket, h]

/-- Measuring the target immediately after one query started at the
basis vector for (i, false, w) returns exactly the requested answer. -/
theorem prob_read (i : I) (w : W) (y : I → Bool) (E : Bool → Prop) :
    (ask (halt (t := 0) (fun a : Register I W => a.2.1))).prob (ket (i,false,w)) y E =
      if E (y i) then 1 else 0 := by
  rw [prob, query_ket, prob_halt_ket]
  cases h : y i <;> simp [flip, h]

/-- A step with an intermediate projective measurement keeps exactly
the amplitudes with the observed label in each branch. -/
theorem prob_measurement {R : Type} [Fintype R] (label : Register I W → R)
    (later : R → Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    (step (Instrument.measurement label) later).prob v y E =
      ∑ r, (later r).prob (fun i => if label i = r then v i else 0) y E := by
  rw [prob]
  refine sum_congr rfl fun r _ => ?_
  have e : act ((Instrument.measurement label).op r) v =
      (fun i => if label i = r then v i else 0) :=
    funext (Instrument.act_projector label r v)
  rw [e]

theorem prob_nonneg (p : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    0 ≤ p.prob v y E := by
  induction p generalizing v with
  | halt out =>
    rw [prob]
    exact sum_nonneg fun _ _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl
  | ask later ih =>
    rw [prob]
    exact ih _
  | step J later ih =>
    rw [prob]
    exact sum_nonneg fun r _ => ih r _

/-- The sum of the two weights equals the total input mass on every array.
In particular this proof does not require consistent substring answers. -/
theorem prob_compl (p : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    p.prob v y E + p.prob v y (fun a => ¬E a) = mass v := by
  induction p generalizing v with
  | halt out =>
    rw [prob, prob, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : E (out i) <;> simp [h]
  | ask later ih =>
    rw [prob, prob, ih, mass_query]
  | step J later ih =>
    rw [prob, prob, ← sum_add_distrib]
    exact (sum_congr rfl (fun r _ => ih r _)).trans (J.complete v)

theorem prob_mono (p : Procedure I W O t) (v : State I W) (y : I → Bool)
    {E F : O → Prop} (h : ∀ a, E a → F a) : p.prob v y E ≤ p.prob v y F := by
  induction p generalizing v with
  | halt out =>
    rw [prob, prob]
    refine sum_le_sum fun i _ => ?_
    by_cases hE : E (out i)
    · simp [hE, h _ hE]
    · simp only [ite_eq_right hE]
      exact ite_nonneg (Complex.normSq_nonneg _) le_rfl
  | ask later ih =>
    rw [prob, prob]
    exact ih _
  | step J later ih =>
    rw [prob, prob]
    exact sum_le_sum fun r _ => ih r _

theorem prob_le (p : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    p.prob v y E ≤ mass v :=
  (le_add_of_nonneg_right (p.prob_nonneg v y (fun a => ¬E a))).trans_eq (p.prob_compl v y E)

theorem prob_smul (p : Procedure I W O t) (c : ℂ) (v : State I W)
    (y : I → Bool) (E : O → Prop) :
    p.prob (c • v) y E = Complex.normSq c * p.prob v y E := by
  induction p generalizing v with
  | halt out =>
    simp only [prob, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sum, mul_ite, mul_zero]
  | ask later ih =>
    rw [prob, prob]
    exact ih _
  | step J later ih =>
    rw [prob, prob, mul_sum]
    exact sum_congr rfl fun r _ => by rw [act_smul, ih r]

theorem prob_normalized (p : Procedure I W O t) (v : State I W)
    (y : I → Bool) (E : O → Prop) :
    p.prob v y E = mass v * p.prob (normalize v) y E := by
  by_cases h : mass v = 0
  · rw [h, zero_mul]
    exact le_antisymm ((p.prob_le v y E).trans_eq h) (p.prob_nonneg v y E)
  · rw [normalize, prob_smul, Complex.normSq_inv, Complex.normSq_ofReal,
        Real.mul_self_sqrt (mass_nonneg v), mul_inv_cancel_left₀ h]

/-- Agreement with the Born rule and conditioning. For a normalized input
the outcome probabilities sum to one by completeness, and each non-null
continuation receives a normalized state by mass_normalize. -/
theorem prob_step_conditioned {R : Type} [Fintype R] (J : Instrument I W R)
    (later : R → Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    (step J later).prob v y E =
      ∑ r, mass (act (J.op r) v) * (later r).prob (normalize (act (J.op r) v)) y E := by
  rw [prob]
  exact sum_congr rfl fun r _ => (later r).prob_normalized _ _ _

/-- The initial amplitudes may already have degree d if some queries
were made on the way to this branch. We never divide by branch weights. -/
theorem prob_degree (p : Procedure I W O t) (E : O → Prop)
    {v : (I → Bool) → State I W} (hv : Amplitudes d v) :
    RealDegree (2 * (d + t)) (fun y => p.prob (v y) y E) := by
  induction p generalizing d v with
  | halt out =>
    simp only [prob]
    refine RealDegree.sum univ
      (fun i y => if E (out i) then Complex.normSq (v y i) else 0) ?_
    intro i
    by_cases h : E (out i)
    · simp only [ite_eq_left h]
      exact (hv i).normSq.mono (by omega)
    · simp only [ite_eq_right h]
      exact RealDegree.const _ 0
  | ask later ih =>
    simp only [prob]
    simpa only [add_assoc, add_comm 1] using ih hv.query
  | step J later ih =>
    simp only [prob]
    exact RealDegree.sum univ
      (fun r y => (later r).prob (act (J.op r) (v y)) y E)
      (fun r => ih r (hv.act (J.op r)))

/-- Real acceptance polynomial and its full Boolean cube bounds. -/
theorem acceptance (p : Procedure I W O t) (v : State I W) (hv : mass v = 1) (E : O → Prop) :
    ∃ P : MvPolynomial I ℝ, P.totalDegree ≤ 2 * t ∧
      (∀ y, atBits P y = p.prob v y E) ∧ (∀ y, 0 ≤ atBits P y ∧ atBits P y ≤ 1) := by
  have init : Amplitudes 0 (fun _ => v) := fun i => ComplexDegree.const 0 (v i)
  obtain ⟨P, hP, eq⟩ := p.prob_degree E init
  refine ⟨P, by simpa using hP, eq, fun y => ?_⟩
  rw [eq]
  exact ⟨p.prob_nonneg _ _ _, (p.prob_le _ _ _).trans_eq hv⟩

end Procedure

variable {n : ℕ}

/-- The bit reported by a correct parity procedure. -/
def oddBit (x : Fin n → Bool) : Bool :=
  decide ((∑ i, SubstringRoutes.toBit (x i)) ≠ 0)

theorem odd_eq_bit (x : Fin n → Bool) : odd x = if oddBit x then (1 : ℝ) else 0 := by
  by_cases h : (∑ i, SubstringRoutes.toBit (x i)) = 0 <;> simp [odd, oddBit, h]

/-- A procedure may return any kind of label together with a fixed decoder
for the parity bit. A lower bound on success probability gives exactly the
promised approximation inequality for the event of reporting one. -/
theorem parity_approx (p : Procedure (Question n) W O t) (v : State (Question n) W)
    (hv : mass v = 1) (decode : O → Bool) {γ : ℝ}
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun a => decode a = oddBit x)) :
    ∀ x, |p.prob v (oracle x) (fun a => decode a = true) - odd x| ≤ 1/2 - γ := by
  intro x
  have sx := success x
  have lo := p.prob_nonneg v (oracle x) (fun a => decode a = true)
  have hi := p.prob_le v (oracle x) (fun a => decode a = true)
  have total := p.prob_compl v (oracle x) (fun a => decode a = true)
  have neg : (fun a => ¬ decode a = true) = (fun a => decode a = false) := by
    funext a
    cases decode a <;> simp
  rw [neg, hv] at total
  rw [hv] at hi
  rw [odd_eq_bit, abs_le]
  cases h : oddBit x <;> rw [h] at sx <;> simp only [Bool.false_eq_true,
    ↓reduceIte] <;> constructor <;> linarith

/-- At the stated advantage, any finite adaptive quantum procedure deciding
parity from ordinary substring queries requires more than n / (2 · 10^8)
queries in the worst case. -/
theorem parity (hn : 1680 ≤ n) (γ : ℝ) (hγ : 0 < γ) (half : γ ≤ 1/2)
    (adv : 1 ≤ γ^1440 * (2 : ℝ)^n)
    (p : Procedure (Question n) W O t) (v : State (Question n) W) (hv : mass v = 1)
    (decode : O → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun a => decode a = oddBit x)) :
    n < 2 * 10^8 * t := by
  obtain ⟨P, bound, repr, range⟩ := p.acceptance v hv (fun a => decode a = true)
  have global : ∀ y, -(1/2-γ) ≤ atBits P y ∧ atBits P y ≤ 1 + (1/2-γ) := by
    intro y
    obtain ⟨lo,hi⟩ := range y
    constructor <;> linarith
  have approx : ∀ x, |atBits P (oracle x) - odd x| ≤ 1/2-γ := by
    intro x
    rw [repr]
    exact parity_approx p v hv decode success x
  have result := SubstringParity.degree hn γ hγ half adv P global approx
  have lower := result.trans_le (Nat.mul_le_mul_left _ bound)
  simpa only [Nat.mul_comm 2 (10^8), Nat.mul_assoc] using lower

/-- Taking the parity of a decoded word succeeds whenever decoding the
whole word succeeds. Reconstruction therefore has the same lower bound. -/
theorem reconstruction (hn : 1680 ≤ n) (γ : ℝ) (hγ : 0 < γ) (half : γ ≤ 1/2)
    (adv : 1 ≤ γ^1440 * (2 : ℝ)^n)
    (p : Procedure (Question n) W O t) (v : State (Question n) W) (hv : mass v = 1)
    (decode : O → Fin n → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun a => decode a = x)) :
    n < 2 * 10^8 * t := by
  refine parity hn γ hγ half adv p v hv (fun a => oddBit (decode a)) ?_
  intro x
  exact (success x).trans (p.prob_mono v (oracle x) (fun _ eq => congrArg oddBit eq))

end Theory.SubstringQuantum
