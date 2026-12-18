module
public import Theory.SubstringQuantum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-!
# Real contractions in the bit-query model

A real program has a distinguished success vector. Each step applies a
contraction, asks one bit query and applies another contraction. Query
addresses can repeat. The branch identifier survives each query.

The compiler completes every contraction to a two-outcome instrument
on the whole complex register. Only the successful branch continues.
For a Boolean decision, failed branches output a fair bit and a final
real contraction is allowed for free. For candidate recovery, failures
return a fixed fallback label and the final measurement reports a label
of the surviving coordinate.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTransfer

open Finset SubstringQuantum
open scoped Classical

variable {I X Y J W O : Type*} {t : ℕ}

/-- Squared Euclidean norm of a real vector. -/
def weight [Fintype X] (v : X → ℝ) : ℝ := ∑ x, v x ^ 2

/-- Ordinary matrix multiplication on a column vector. -/
def applyR [Fintype X] (A : Y → X → ℝ) (v : X → ℝ) (y : Y) : ℝ :=
  ∑ x, A y x * v x

/-- A real contraction on the indicated spaces, including nonsquare maps. -/
def Contracts [Fintype X] [Fintype Y] (A : Y → X → ℝ) : Prop :=
  ∀ v, weight (applyR A v) ≤ weight v

/-- The label need not be injective. -/
def answer (l : J → I) (y : I → Bool) (w : J × Bool → ℝ) (a : J × Bool) : ℝ :=
  w (a.1, if y (l a.1) then !a.2 else a.2)

/-- One fixed pair of real contractions with a query in between. -/
structure Step (I X J : Type*) [Fintype X] [Fintype J] where
  label : J → I
  pre : J × Bool → X → ℝ
  post : X → J × Bool → ℝ
  pre_le : Contracts pre
  post_le : Contracts post

section Program
variable [Fintype X] [Fintype J]

def Step.run (s : Step I X J) (y : I → Bool) (v : X → ℝ) : X → ℝ :=
  applyR s.post (answer s.label y (applyR s.pre v))

/-- Run the actions in list order, with no branch renormalization. -/
def run (ss : List (Step I X J)) (y : I → Bool) (v : X → ℝ) : X → ℝ :=
  ss.foldl (fun w s => s.run y w) v

theorem run_nil (y : I → Bool) (v : X → ℝ) :
    run ([] : List (Step I X J)) y v = v := rfl

theorem run_cons (s : Step I X J) (ss : List (Step I X J)) (y : I → Bool) (v : X → ℝ) :
    run (s :: ss) y v = run ss y (s.run y v) := rfl

theorem run_append (ss ts : List (Step I X J)) (y : I → Bool) (v : X → ℝ) :
    run (ss ++ ts) y v = run ts y (run ss y v) := List.foldl_append

end Program

section Completion
open Matrix

/-- Spectral factorization in the original real coordinate system. -/
private theorem spectral_gram [Fintype X] [DecidableEq X] (M : Matrix X X ℝ)
    (hM : M.PosSemidef) : ∃ B : Matrix X X ℝ, Bᴴ * B = M := by
  let U : Matrix X X ℝ := hM.1.eigenvectorUnitary
  let d : X → ℝ := fun i => Real.sqrt (hM.1.eigenvalues i)
  refine ⟨diagonal d * Uᴴ, ?_⟩
  have hd : (diagonal d)ᴴ * diagonal d = diagonal (RCLike.ofReal ∘ hM.1.eigenvalues) := by
    have ht : (diagonal d)ᴴ = diagonal d := by
      ext i j
      by_cases h : i = j <;> simp [h, Ne.symm]
    rw [ht, diagonal_mul_diagonal, RCLike.ofReal_real_eq_id]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hM.eigenvalues_nonneg i))
  rw [conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc, Matrix.mul_assoc U,
    hd]
  simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
    hM.1.spectral_theorem.symm

/-- Real contraction on a finite square space admits a residual block, with
an identity on all column pairs. This also certifies the complex extension. -/
theorem Contracts.completion [Fintype X] {A : X → X → ℝ} (hA : Contracts A) :
    ∃ B : X → X → ℝ, ∀ j k,
      (∑ i, A i j * A i k) + (∑ i, B i j * B i k) = if j = k then 1 else 0 := by
  let L := Matrix.of A
  have hp : (1 - Lᴴ * L).PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr
      ⟨isHermitian_one.sub (isHermitian_conjTranspose_mul_self L), ?_⟩
    intro v
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, ← mulVec_mulVec,
      dotProduct_mulVec, conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
    apply sub_nonneg.mpr
    simpa only [dotProduct, Matrix.mulVec, L, Matrix.of_apply, weight, pow_two,
      applyR] using hA v
  obtain ⟨B, hB⟩ := spectral_gram _ hp
  have he : Lᴴ * L + Bᴴ * B = 1 := by rw [hB, add_sub_cancel]
  refine ⟨B, fun j k => ?_⟩
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.one_apply, L, Matrix.of_apply] using congrArg (fun N => N j k) he

end Completion

section Padding

/-- Extension by zero along an injection. -/
private def push (e : X ↪ W) (v : X → ℝ) : W → ℝ :=
  Function.extend e v (fun _ => 0)

private theorem push_in (e : X ↪ W) (v : X → ℝ) (x : X) : push e v (e x) = v x :=
  e.injective.extend_apply _ _ _

private theorem push_out (e : X ↪ W) (v : X → ℝ) {w : W} (h : w ∉ Set.range e) :
    push e v w = 0 :=
  Function.extend_apply' _ _ _ h

private theorem weight_push [Fintype X] [Fintype W] (e : X ↪ W) (v : X → ℝ) :
    weight (push e v) = weight v := by
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro w h
    simp [push_out e v h]
  · intro x
    rw [push_in]

private theorem weight_pull [Fintype X] [Fintype W] (e : X ↪ W) (v : W → ℝ) :
    weight (v ∘ e) ≤ weight v := by
  have h : (∑ i ∈ univ.image e, v i ^ 2) ≤ ∑ i, v i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => sq_nonneg (v i)
  rw [sum_image e.injective.injOn] at h
  exact h

/-- Two independent embeddings into one ambient space. Their ranges
may overlap. The padded matrix vanishes on every unused row and column. -/
private def pad (d : X ↪ W) (e : Y ↪ W) (A : Y → X → ℝ) (i j : W) : ℝ :=
  push e (fun y => push d (A y) j) i

variable [Fintype X] [Fintype W]

private theorem applyR_pad (d : X ↪ W) (e : Y ↪ W) (A : Y → X → ℝ) (v : W → ℝ) :
    applyR (pad d e A) v = push e (applyR A (v ∘ d)) := by
  funext w
  by_cases h : w ∈ Set.range e
  · obtain ⟨y, rfl⟩ := h
    simp only [applyR, pad, push_in]
    symm
    apply Fintype.sum_of_injective d d.injective
    · intro j hj
      rw [push_out d _ hj, zero_mul]
    · intro x
      rw [push_in]
      rfl
  · simp only [applyR, pad, push_out e _ h, zero_mul, sum_const_zero]

private theorem pad_contracts [Fintype Y] (d : X ↪ W) (e : Y ↪ W)
    {A : Y → X → ℝ} (hA : Contracts A) : Contracts (pad d e A) := by
  intro v
  rw [applyR_pad, weight_push]
  exact (hA (v ∘ d)).trans (weight_pull d v)

end Padding

section Register

private def liftGate (A : Register I W → Register I W → ℝ) : Gate I W :=
  fun i j => A i j

private def liftState (v : Register I W → ℝ) : State I W :=
  fun i => v i

private def encode (d : X ↪ Register I W) (v : X → ℝ) : State I W :=
  liftState (push d v)

/-- An ordinary coordinate can use the same query address as any other. -/
private def store (i : I) (e : X ↪ W) : X ↪ Register I W where
  toFun x := (i, false, e x)
  inj' := fun _ _ h => e.injective (congrArg (fun p => p.2.2) h)

/-- Keep the query's name as well as its address and answer bit. -/
private def address (e : J ↪ W) (l : J → I) : J × Bool ↪ Register I W where
  toFun a := (l a.1, a.2, e a.1)
  inj' := fun _ _ h =>
    Prod.ext (e.injective (congrArg (fun p => p.2.2) h)) (congrArg (fun p => p.2.1) h)

private theorem query_encode (e : J ↪ W) (l : J → I) (y : I → Bool) (v : J × Bool → ℝ) :
    query y (encode (address e l) v) = encode (address e l) (answer l y v) := by
  have hf (a : J × Bool) : flip y (address e l a) =
      address e l (a.1, if y (l a.1) then !a.2 else a.2) := by
    change SubstringQuantum.flip y (l a.1, a.2, e a.1) =
      (l a.1, if y (l a.1) then !a.2 else a.2, e a.1)
    cases h : y (l a.1) <;> simp [SubstringQuantum.flip, h]
  funext i
  by_cases hi : i ∈ Set.range (address e l)
  · obtain ⟨a, rfl⟩ := hi
    simp only [query, encode, liftState, hf, push_in, answer]
  · have hfi : flip y i ∉ Set.range (address e l) := by
      rintro ⟨a, ha⟩
      apply hi
      refine ⟨_, (hf a).symm.trans ?_⟩
      rw [ha, flip_involutive y i]
    simp only [query, encode, liftState, push_out _ _ hi, push_out _ _ hfi]

variable [Fintype I] [Fintype W]

private theorem mass_encode [Fintype X] (d : X ↪ Register I W) (v : X → ℝ) :
    mass (encode d v) = weight v := by
  simpa only [weight, pow_two, mass, encode, liftState, Complex.normSq_ofReal] using
    weight_push d v

private theorem act_liftGate (A : Register I W → Register I W → ℝ) (v : Register I W → ℝ) :
    act (liftGate A) (liftState v) = liftState (applyR A v) := by
  funext i
  simp only [act, liftGate, liftState, applyR, Complex.ofReal_sum, Complex.ofReal_mul]

private theorem act_pad [Fintype X] (d : X ↪ Register I W) (e : Y ↪ Register I W)
    (A : Y → X → ℝ) (v : X → ℝ) :
    act (liftGate (pad d e A)) (encode d v) = encode e (applyR A v) := by
  have h : push d v ∘ d = v := funext (push_in d v)
  rw [encode, act_liftGate, applyR_pad, h, encode]

/-- The success branch has exactly the requested matrix. The other
branch carries whatever squared norm the matrix removes. -/
private theorem instrument {A : Register I W → Register I W → ℝ} (hA : Contracts A) :
    ∃ D : Instrument I W Bool, D.op true = liftGate A := by
  obtain ⟨B, hB⟩ := hA.completion
  let K : Bool → Gate I W := fun b => if b then liftGate A else liftGate B
  refine ⟨⟨K, Instrument.complete_of_columns K ?_⟩, rfl⟩
  intro j k
  have h := congrArg Complex.ofReal (hB j k)
  simpa only [K, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, liftGate,
    Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_mul,
    apply_ite Complex.ofReal, Complex.ofReal_zero, Complex.ofReal_one] using h

end Register

section Coin
variable [Fintype I] [Fintype W]

def halfAmp : ℂ := (Real.sqrt (1 / 2) : ℂ)

private theorem normSq_halfAmp : Complex.normSq halfAmp = 1 / 2 := by
  rw [halfAmp, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]

def halfGate (i j : Register I W) : ℂ := if i = j then halfAmp else 0

private theorem act_halfGate (v : State I W) : act halfGate v = halfAmp • v := by
  funext i
  simp [act, halfGate, ite_mul]

def toss : Instrument I W Bool where
  op _ := halfGate
  complete v := by
    rw [Fintype.sum_bool, act_halfGate, mass_smul, normSq_halfAmp]
    ring

/-- A fair choice of two continuations, preserving the incoming vector
up to the amplitude factor for the branch. -/
def choose (p q : Procedure I W O t) : Procedure I W O t :=
  .step toss (fun b => if b then p else q)

theorem prob_choose (p q : Procedure I W O t) (v : State I W) (y : I → Bool) (E : O → Prop) :
    (choose p q).prob v y E = (p.prob v y E + q.prob v y E) / 2 := by
  rw [choose, Procedure.prob, Fintype.sum_bool]
  change p.prob (act halfGate v) y E + q.prob (act halfGate v) y E = _
  rw [act_halfGate, Procedure.prob_smul, Procedure.prob_smul, normSq_halfAmp]
  ring

/-- Fair fallback at any remaining query budget. -/
def fair : Procedure I W Bool t :=
  choose (.halt (fun _ => true)) (.halt (fun _ => false))

theorem prob_fair (v : State I W) (y : I → Bool) :
    (fair (t := t)).prob v y (· = true) = mass v / 2 := by
  simp [fair, prob_choose, Procedure.prob, mass]

end Coin

section Mixture
variable [Fintype I] [Fintype W]

/-- A fixed ket can be prepared as any prescribed unit vector, with
unused input columns handled by the other Kraus outcome. -/
private theorem prepare (a : Register I W) (p : Procedure I W O t) (v : State I W)
    (hv : mass v = 1) :
    ∃ q : Procedure I W O t, ∀ y E, q.prob (ket a) y E = p.prob v y E := by
  let K : Bool → Gate I W := fun b i j =>
    if b then (if j = a then v i else 0)
    else (if i = j then if i = a then 0 else 1 else 0)
  have yes (w : State I W) : act (K true) w = w a • v := by
    funext i
    simp [act, K, mul_comm]
  have no (w : State I W) : act (K false) w = (fun i => if i = a then 0 else w i) := by
    funext i
    simp [act, K, ite_mul]
  have hc (w : State I W) : ∑ b, mass (act (K b) w) = mass w := by
    rw [Fintype.sum_bool, yes, no, mass_smul, hv, mul_one]
    have h : Complex.normSq (w a) = ∑ i, if i = a then Complex.normSq (w i) else 0 :=
      by simp
    rw [h, mass, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i = a <;> simp [hi]
  let D : Instrument I W Bool := ⟨K, hc⟩
  refine ⟨.step D (fun _ => p), fun y E => ?_⟩
  rw [Procedure.prob, Fintype.sum_bool]
  change p.prob (act (K true) (ket a)) y E + p.prob (act (K false) (ket a)) y E = _
  have hs : act (K true) (ket a) = v := by rw [yes]; simp [ket]
  have hf : mass (act (K false) (ket a)) = 0 := by
    have h := hc (ket a)
    rw [Fintype.sum_bool, hs, hv, mass_ket] at h
    linarith
  rw [hs, le_antisymm ((p.prob_le _ y E).trans_eq hf) (p.prob_nonneg _ y E), add_zero]

/-- Equal mixture also permits two unrelated initial states. -/
theorem mix (p q : Procedure I W O t) (v w : State I W) (hv : mass v = 1) (hw : mass w = 1) :
    ∃ r : Procedure I W O t, ∃ u, mass u = 1 ∧ ∀ y E,
      r.prob u y E = (p.prob v y E + q.prob w y E) / 2 := by
  have hn : Nonempty (Register I W) := by
    by_contra! he
    simp [mass] at hv
  obtain ⟨a⟩ := hn
  obtain ⟨p', hp⟩ := prepare a p v hv
  obtain ⟨q', hq⟩ := prepare a q w hw
  exact ⟨choose p' q', ket a, mass_ket a, fun y E => by rw [prob_choose, hp, hq]⟩

end Mixture

section Compile
variable [Fintype I] [Fintype W] [Fintype X] [Fintype Y] [Fintype J]

/-- Prepend a contraction to a continuation. The residual branch is
measured before the continuation and gives a fair output. -/
private theorem prepend (d : X ↪ Register I W) (e : Y ↪ Register I W)
    (A : Y → X → ℝ) (hA : Contracts A) (p : Procedure I W Bool t) :
    ∃ q : Procedure I W Bool t, ∀ v y, q.prob (encode d v) y (· = true) =
      (weight v - weight (applyR A v)) / 2 + p.prob (encode e (applyR A v)) y (· = true) := by
  obtain ⟨D, hD⟩ := instrument (pad_contracts d e hA)
  refine ⟨.step D (fun b => if b then p else fair), fun v y => ?_⟩
  have hs : act (D.op true) (encode d v) = encode e (applyR A v) :=
    hD ▸ act_pad d e A v
  have h := D.complete (encode d v)
  rw [Fintype.sum_bool, hs, mass_encode, mass_encode] at h
  rw [Procedure.prob, Fintype.sum_bool]
  change p.prob (act (D.op true) (encode d v)) y (· = true) +
    (fair (t := t)).prob (act (D.op false) (encode d v)) y (· = true) = _
  rw [hs, prob_fair]
  linarith

/-- A final computational-basis measurement on the success coordinates. -/
private theorem measure (d : Y ↪ Register I W) (out : Y → Bool) :
    ∃ p : Procedure I W Bool 0, ∀ v y, p.prob (encode d v) y (· = true) =
      ∑ a, if out a then v a ^ 2 else 0 := by
  let read := Function.extend d out (fun _ => false)
  have hr (a) : read (d a) = out a := d.injective.extend_apply _ _ _
  refine ⟨.halt read, fun v y => ?_⟩
  rw [Procedure.prob]
  symm
  apply Fintype.sum_of_injective d d.injective
  · intro i hi
    simp [encode, liftState, push_out d v hi]
  · intro a
    simp [hr, encode, liftState, push_in, Complex.normSq_ofReal, pow_two]

/-- Prepend one pre-query contraction, the oracle, and one post-query
contraction. Norm preservation by the query cancels the middle weights. -/
private theorem prependStep (d : X ↪ Register I W) (e : J ↪ W) (s : Step I X J)
    (p : Procedure I W Bool t) :
    ∃ q : Procedure I W Bool (t + 1), ∀ v y, q.prob (encode d v) y (· = true) =
      (weight v - weight (s.run y v)) / 2 + p.prob (encode d (s.run y v)) y (· = true) := by
  obtain ⟨r, hr⟩ := prepend (address e s.label) d s.post s.post_le p
  obtain ⟨q, hq⟩ := prepend d (address e s.label) s.pre s.pre_le (.ask r)
  refine ⟨q, fun v y => ?_⟩
  have h := mass_query y (encode (address e s.label) (applyR s.pre v))
  rw [query_encode, mass_encode, mass_encode] at h
  rw [hq, Procedure.prob, query_encode, hr, h, Step.run]
  ring

/-- The same procedure works on all real initial vectors and all oracle
arrays. It uses one query per step along the success branch. The expression
counts the entire missing mass, including losses at the final contraction. -/
private theorem assemble (d : X ↪ Register I W) (e : J ↪ W) (f : Y ↪ Register I W)
    (ss : List (Step I X J)) (A : Y → X → ℝ) (hA : Contracts A) (out : Y → Bool) :
    ∃ p : Procedure I W Bool ss.length, ∀ v y, p.prob (encode d v) y (· = true) =
      (weight v - weight (applyR A (run ss y v))) / 2 +
      ∑ a, if out a then (applyR A (run ss y v) a) ^ 2 else 0 := by
  induction ss with
  | nil =>
    obtain ⟨p, hp⟩ := measure f out
    obtain ⟨q, hq⟩ := prepend d f A hA p
    exact ⟨q, fun v y => by rw [hq, hp, run_nil]⟩
  | cons s ss ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨q, hq⟩ := prependStep d e s p
    refine ⟨q, fun v y => ?_⟩
    rw [hq, hp, run_cons]
    ring

variable [Nonempty I]

/-- Compile into any workspace admitting the three specified embeddings.
Their images can overlap. All branches are included in the probability,
including the branches that terminate without using the whole budget. -/
theorem compileWith (eX : X ↪ W) (eJ : J ↪ W) (eY : Y ↪ W)
    (ss : List (Step I X J)) (v : X → ℝ) (hv : weight v = 1)
    (A : Y → X → ℝ) (hA : Contracts A) (out : Y → Bool) :
    ∃ p : Procedure I W Bool ss.length, ∃ w, mass w = 1 ∧ ∀ y, p.prob w y (· = true) =
      (1 - weight (applyR A (run ss y v))) / 2 +
      ∑ a, if out a then (applyR A (run ss y v) a) ^ 2 else 0 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨p, hp⟩ := assemble (store i eX) eJ (store i eY) ss A hA out
  exact ⟨p, encode (store i eX) v, (mass_encode _ _).trans hv, fun y => by rw [hp, hv]⟩

omit [Nonempty I] in
/-- A contraction with a fixed fallback retains the successful branch's
contribution to every output event. -/
private theorem prependCandidate (d : X ↪ Register I W) (e : Y ↪ Register I W)
    (A : Y → X → ℝ) (hA : Contracts A) (p : Procedure I W O t) (fallback : O) :
    ∃ q : Procedure I W O t, ∀ v y E,
      p.prob (encode e (applyR A v)) y E ≤ q.prob (encode d v) y E := by
  obtain ⟨D, hD⟩ := instrument (pad_contracts d e hA)
  let stop : Procedure I W O t := .halt (fun _ => fallback)
  refine ⟨.step D (fun b => if b then p else stop), fun v y E => ?_⟩
  rw [Procedure.prob, Fintype.sum_bool]
  change _ ≤ p.prob (act (D.op true) (encode d v)) y E +
    stop.prob (act (D.op false) (encode d v)) y E
  rw [hD, act_pad]
  exact le_add_of_nonneg_right (stop.prob_nonneg _ _ _)

/-- Measure the surviving coordinates and report their labels, returning
the label of x₀ on failure. Labels can coincide, so each squared coordinate
is a lower bound on the probability of its label. -/
theorem compileCandidate (eX : X ↪ W) (eJ : J ↪ W) (x₀ : X)
    (ss : List (Step I X J)) (v : X → ℝ) (hv : weight v = 1) (out : X → O) :
    ∃ p : Procedure I W O ss.length, ∃ w, mass w = 1 ∧ ∀ y x,
      (run ss y v x) ^ 2 ≤ p.prob w y (· = out x) := by
  obtain ⟨i⟩ := ‹Nonempty I›
  let d := store i eX
  suffices ∃ p : Procedure I W O ss.length, ∀ u y x,
      (run ss y u x) ^ 2 ≤ p.prob (encode d u) y (· = out x) by
    obtain ⟨p, hp⟩ := this
    exact ⟨p, encode d v, (mass_encode d v).trans hv, hp v⟩
  induction ss with
  | nil =>
    let read := Function.extend d out (fun _ => out x₀)
    have hr (x) : read (d x) = out x := d.injective.extend_apply _ _ _
    refine ⟨.halt read, fun u y x => ?_⟩
    rw [run_nil, Procedure.prob]
    refine le_trans ?_ (single_le_sum (f := fun i =>
      if read i = out x then Complex.normSq (encode d u i) else 0)
      (fun _ _ => ite_nonneg (Complex.normSq_nonneg _) le_rfl) (mem_univ (d x)))
    simp [hr, encode, liftState, push_in, Complex.normSq_ofReal, pow_two]
  | cons s ss ih =>
    obtain ⟨p, hp⟩ := ih
    obtain ⟨r, hr⟩ := prependCandidate (address eJ s.label) d s.post s.post_le p (out x₀)
    obtain ⟨q, hq⟩ := prependCandidate d (address eJ s.label) s.pre s.pre_le (.ask r) (out x₀)
    refine ⟨q, fun u y x => le_trans ?_ (hq u y _)⟩
    rw [run_cons, Procedure.prob, query_encode]
    exact (hp (s.run y u) y x).trans (hr _ _ _)

/-- Workspace obtained by adjoining the three finite coordinate spaces. -/
theorem compile (ss : List (Step I X J)) (v : X → ℝ) (hv : weight v = 1)
    (A : Y → X → ℝ) (hA : Contracts A) (out : Y → Bool) :
    ∃ p : Procedure I (X ⊕ J ⊕ Y) Bool ss.length, ∃ w, mass w = 1 ∧ ∀ y,
      p.prob w y (· = true) = (1 - weight (applyR A (run ss y v))) / 2 +
        ∑ a, if out a then (applyR A (run ss y v) a) ^ 2 else 0 :=
  compileWith .inl (Function.Embedding.inl.trans .inr) (Function.Embedding.inr.trans .inr)
    ss v hv A hA out

end Compile

end Theory.SubstringTransfer
