module
public import Theory.SubstringQuantum
public import Theory.SubstringCrux
import Mathlib.Tactic.Ring

/-!
# Total probability of recovering a hidden input

We keep an amplitude for every terminal measurement history and basis
coordinate. At Boolean inputs their squared norms sum to one. After
substituting edge monomials, a vector form of the polydisc and torus
estimates controls the sum of squares of all collected coefficients.
The number of exponents active at each input then bounds the total
probability of decoding the input correctly, summed over a finite set.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringMass

open Finset SubstringCrux SubstringQuantum
open scoped Classical ComplexConjugate

universe u

variable {I X E : Type} [Fintype I] [Fintype E] [Fintype X]
  {Z : Type u} {O : Type*} [Fintype Z] {t : ℕ}

/-- Distinct exponent vectors contributed by at most t true answers. -/
def active (e : I → E → ℕ) (y : I → Bool) (t : ℕ) : Finset (E → ℕ) :=
  (((univ : Finset (Finset I)).filter fun s => s.card ≤ t ∧ ∀ i ∈ s, y i = true).image
    fun s => ∑ i ∈ s, e i)

/-- Keep different branches as separate coordinates. The squared norms
already include all intermediate measurement probabilities. -/
private theorem flatten (p : Procedure I Z O t) {d : ℕ} {w : (I → Bool) → State I Z}
    (hw : Amplitudes d w) :
    ∃ (A : Type u) (_ : Fintype A) (f : A → (I → Bool) → ℂ) (out : A → O),
      (∀ a, ComplexDegree (d + t) (f a)) ∧
      (∀ y, ∑ a, ‖f a y‖ ^ 2 = mass (w y)) ∧
      ∀ y P, p.prob (w y) y P = ∑ a, if P (out a) then ‖f a y‖ ^ 2 else 0 := by
  induction p generalizing d w with
  | halt out =>
    refine ⟨Register I Z, inferInstance, fun a y => w y a, out, fun a => ?_,
      fun y => ?_, fun y P => ?_⟩
    · exact ⟨(hw a).1.mono (Nat.le_add_right _ _), (hw a).2.mono (Nat.le_add_right _ _)⟩
    · simp only [mass, Complex.normSq_eq_norm_sq]
    · simp only [Procedure.prob, Complex.normSq_eq_norm_sq]
  | ask later ih =>
    obtain ⟨A, inst, f, out, deg, total, prob⟩ := ih hw.query
    refine ⟨A, inst, f, out, ?_, ?_, ?_⟩
    · simpa only [Nat.add_assoc, Nat.add_comm 1] using deg
    · simpa only [mass_query] using total
    · simpa only [Procedure.prob] using prob
  | step J later ih =>
    choose A inst f out deg total prob using fun r => ih r (hw.act (J.op r))
    refine ⟨Sigma A, inferInstance, fun a => f a.1 a.2, fun a => out a.1 a.2,
      fun a => deg _ _, fun y => ?_, fun y P => ?_⟩
    · rw [Fintype.sum_sigma]
      exact (sum_congr rfl fun r _ => total r y).trans (J.complete _)
    · rw [Procedure.prob, Fintype.sum_sigma]
      exact sum_congr rfl fun r _ => prob r y P

private def terms (I : Type) [Fintype I] (t : ℕ) : Finset (Finset I) :=
  univ.filter fun s => s.card ≤ t

/-- Use the same set of query monomials for all coordinates. -/
private theorem realExpansion {f : (I → Bool) → ℝ} (hf : RealDegree t f) :
    ∃ a : Finset I → ℂ, ∀ y, multi (terms I t) a (bit y) = (f y : ℂ) := by
  obtain ⟨p, hp, eval⟩ := hf
  obtain ⟨S, a, deg, repr⟩ := SubstringParity.multilinearize p
  have sub : S ⊆ terms I t := fun s hs =>
    mem_filter.mpr ⟨mem_univ _, (deg s hs).trans hp⟩
  refine ⟨fun s => if s ∈ S then (a s : ℂ) else 0, fun y => ?_⟩
  rw [← eval y, ← repr y, ← predictCast]
  simp only [multi, ite_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr sub]

private theorem expansion {f : (I → Bool) → ℂ} (hf : ComplexDegree t f) :
    ∃ a : Finset I → ℂ, ∀ y, multi (terms I t) a (bit y) = f y := by
  obtain ⟨a, ha⟩ := realExpansion hf.1
  obtain ⟨b, hb⟩ := realExpansion hf.2
  refine ⟨fun s => a s + b s * Complex.I, fun y => ?_⟩
  rw [← Complex.re_add_im (f y), ← ha y, ← hb y]
  simp only [multi, add_mul, sum_add_distrib, sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_right_comm _ _ _)

variable {A : Type*} [Fintype A]

/-- Project onto the vector at the point being estimated. The Boolean
bound for this projection equals the length of that vector. -/
private theorem vectorPolydisc (a : A → Finset I → ℂ)
    (unit : ∀ y, ∑ j, ‖multi (terms I t) (a j) (bit y)‖ ^ 2 = 1)
    (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    ∑ j, ‖multi (terms I t) (a j) z‖ ^ 2 ≤ (2 * (16 : ℝ) ^ t) ^ 2 := by
  let v (j) := multi (terms I t) (a j) z
  let N := ∑ j, ‖v j‖ ^ 2
  have hN : 0 ≤ N := sum_nonneg fun _ _ => sq_nonneg _
  let b (s) := ∑ j, conj (v j) * a j s
  have project (x) : multi (terms I t) b x =
      ∑ j, conj (v j) * multi (terms I t) (a j) x := by
    simp only [multi, b, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  have vertices (x : I → ℂ) (hx : ∀ i, x i = 0 ∨ x i = 1) :
      ‖multi (terms I t) b x‖ ≤ Real.sqrt N := by
    let y := fun i => decide (x i = 1)
    have eq : x = bit y := by
      funext i
      rcases hx i with hi | hi <;> simp [bit, y, hi]
    rw [eq, project]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul, Complex.norm_conj]
    apply Real.le_sqrt_of_sq_le
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    rw [unit, mul_one]
  have hp := polydisc (terms I t) b t (fun _ hs => (mem_filter.mp hs).2)
    (Real.sqrt N) (Real.sqrt_nonneg _) vertices 1 zero_le_one z hz
  have eq : multi (terms I t) b z = (N : ℂ) := by
    rw [project]
    simp only [N, v, Complex.ofReal_sum, Complex.ofReal_pow, Complex.conj_mul']
  rw [eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN,
    show (8 : ℝ) * (1 + 1) = 16 by norm_num] at hp
  change N ≤ _
  rcases hN.eq_or_lt with h | h
  · exact h.symm.le.trans (sq_nonneg _)
  apply le_of_mul_le_mul_left _ h
  calc
    N * N = N ^ 2 := (pow_two _).symm
    _ ≤ (2 * Real.sqrt N * 16 ^ t) ^ 2 := pow_le_pow_left₀ hN hp _
    _ = N * (2 * 16 ^ t) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt hN]; ring

/-- Average the squared vector length on the torus. The coefficient of
each pair of exponents sums the cross terms over all coordinates. -/
private theorem vectorTorus (S : Finset (E → ℕ)) (c : A → (E → ℕ) → ℂ) (K : ℝ)
    (bounded : ∀ z : E → ℂ, (∀ i, ‖z i‖ = 1) →
      ∑ j, ‖∑ α ∈ S, c j α * edgeTerm α z‖ ^ 2 ≤ K) :
    ∑ j, ∑ α ∈ S, ‖c j α‖ ^ 2 ≤ K := by
  let f (p : (E → ℕ) × (E → ℕ)) (z : E → ℂ) :=
    edgeTerm p.1 z * conj (edgeTerm p.2 z)
  let a (p : (E → ℕ) × (E → ℕ)) := ∑ j, c j p.1 * conj (c j p.2)
  have mult (p) (x y : E → ℂ) : f p (x * y) = f p x * f p y := by
    simp only [f, termMul, map_mul]
    ring
  let T := ∑ j, ∑ α ∈ S, ‖c j α‖ ^ 2
  have ht : 0 ≤ T := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖(T : ℂ)‖ = T := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  change T ≤ K
  rw [← hnorm]
  refine removeModes (fun z : E → ℂ => ∀ i, ‖z i‖ = 1) ⟨1, by simp⟩
    (fun x y hx hy i => by simp [hx, hy]) f mult
    S.offDiag a _ _ (fun p hp => termFlip (mem_offDiag.mp hp).2.2) ?_
  intro z hz
  have diag : (T : ℂ) = ∑ p ∈ S.diag, a p * f p z := by
    rw [sum_diag]
    simp only [T, a, f, Complex.ofReal_sum, Complex.ofReal_pow, Complex.mul_conj',
      termUnit _ hz, Complex.ofReal_one, one_pow, mul_one]
    rw [sum_comm]
  let v (j) := ∑ α ∈ S, c j α * edgeTerm α z
  have expansion : (∑ p ∈ S ×ˢ S, a p * f p z) = ((∑ j, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [a, sum_mul, Complex.ofReal_sum, Complex.ofReal_pow]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_product, ← Complex.mul_conj']
    dsimp only [v]
    rw [map_sum, sum_mul]
    refine sum_congr rfl fun α _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun β _ => ?_
    simp only [f, map_mul]
    ring
  rw [diag, ← sum_union (disjoint_diag_offDiag S), diag_union_offDiag, expansion,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
  exact bounded z hz

private def exponent (e : I → E → ℕ) (s : Finset I) : E → ℕ := ∑ i ∈ s, e i

private def modes (e : I → E → ℕ) (t : ℕ) : Finset (E → ℕ) :=
  (terms I t).image (exponent e)

private def collect (e : I → E → ℕ) (t : ℕ) (a : Finset I → ℂ) (α : E → ℕ) : ℂ :=
  ∑ s ∈ terms I t with exponent e s = α, a s

/-- Collect repeated exponents before squaring any coefficients. -/
private theorem substitute (e : I → E → ℕ) (a : Finset I → ℂ) (z : E → ℂ) :
    (∑ α ∈ modes e t, collect e t a α * edgeTerm α z) =
      multi (terms I t) a (fun i => edgeTerm (e i) z) := by
  have hm (s) (hs : s ∈ terms I t) : exponent e s ∈ modes e t :=
    mem_image_of_mem _ hs
  unfold multi
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun α _ => ?_
  rw [collect, sum_mul]
  refine sum_congr rfl fun s hs => ?_
  rw [← (mem_filter.mp hs).2]
  simp only [edgeTerm, exponent, Finset.sum_apply, ← prod_pow_eq_pow_sum]
  rw [prod_comm]

private theorem energy (e : I → E → ℕ) (a : A → Finset I → ℂ)
    (unit : ∀ y, ∑ j, ‖multi (terms I t) (a j) (bit y)‖ ^ 2 = 1) :
    ∑ j, ∑ α ∈ modes e t, ‖collect e t (a j) α‖ ^ 2 ≤ (2 * (16 : ℝ) ^ t) ^ 2 := by
  apply vectorTorus (modes e t) (fun j => collect e t (a j))
  intro z hz
  simp only [substitute]
  exact vectorPolydisc a unit _ (fun _ => (termUnit _ hz).le)

/-- A product of query monomials is enabled exactly when each factor
is enabled, including when several factors use the same edge. -/
private theorem active_eq (e : I → E → ℕ) (y : I → Bool) (n : E → Bool)
    (exactOn : ∀ i, y i = true ↔ Enabled n (e i)) :
    active e y t = (modes e t).filter (Enabled n) := by
  have criterion (s : Finset I) : Enabled n (exponent e s) ↔ ∀ i ∈ s, y i = true := by
    constructor
    · intro en i hi
      apply (exactOn i).mpr
      intro j hj
      apply en j
      rw [exponent, Finset.sum_apply]
      exact ne_of_gt ((Nat.pos_of_ne_zero hj).trans_le
        (single_le_sum (f := fun i => e i j) (fun _ _ => Nat.zero_le _) hi))
    · intro yes j hj
      by_contra off
      apply hj
      rw [exponent, Finset.sum_apply]
      refine sum_eq_zero fun i hi => ?_
      exact by_contra fun h => off ((exactOn i).mp (yes i hi) j h)
  rw [modes, filter_image]
  simp only [terms, filter_filter, criterion]
  rfl

private theorem evaluate (e : I → E → ℕ) (a : Finset I → ℂ) (y : I → Bool)
    (n : E → Bool) (exactOn : ∀ i, y i = true ↔ Enabled n (e i)) :
    (∑ α ∈ active e y t, collect e t a α) = multi (terms I t) a (bit y) := by
  have bits : (fun i => edgeTerm (e i) (bit n)) = bit y := by
    funext i
    simp only [enabledValue, bit, exactOn]
  have h := substitute (t := t) e a (bit n)
  rw [bits] at h
  rw [active_eq e y n exactOn, sum_filter]
  simpa only [enabledValue, mul_ite, mul_one, mul_zero] using h

private theorem coordinate (e : I → E → ℕ) (a : Finset I → ℂ) (y : I → Bool)
    (n : E → Bool) (exactOn : ∀ i, y i = true ↔ Enabled n (e i))
    (B : ℕ) (size : (active e y t).card ≤ B) :
    ‖multi (terms I t) a (bit y)‖ ^ 2 ≤
      B * ∑ α ∈ modes e t, ‖collect e t a α‖ ^ 2 := by
  rw [← evaluate e a y n exactOn]
  have cs := sum_mul_sq_le_sq_mul_sq (active e y t) (fun _ => (1 : ℝ))
    (fun α => ‖collect e t a α‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (cs.trans ?_)
  have sub : active e y t ⊆ modes e t := by
    rw [active_eq e y n exactOn]
    exact filter_subset _ _
  exact mul_le_mul (Nat.cast_le.mpr size)
    (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _)
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

/-- A uniform bound on the number of active exponents bounds the sum of
the recovery probabilities. Each terminal coordinate can contribute to
the correct output event for at most one input. -/
theorem bound (p : Procedure I Z O t) (v : State I Z) (hv : mass v = 1)
    (decode : O → X) (Y : X → I → Bool) (C : Finset X) (e : I → E → ℕ)
    (net : X → E → Bool)
    (exactOn : ∀ x ∈ C, ∀ i, Y x i = true ↔ Enabled (net x) (e i))
    (B : ℕ) (size : ∀ x ∈ C, (active e (Y x) t).card ≤ B) :
    ∑ x ∈ C, p.prob v (Y x) (fun z => decode z = x) ≤ B * (2 * (16 : ℝ) ^ t) ^ 2 := by
  have init : Amplitudes 0 (fun _ => v) := fun i => ComplexDegree.const 0 (v i)
  obtain ⟨A, inst, f, out, deg, total, prob⟩ := flatten p init
  rw [Nat.zero_add] at deg
  choose a repr using fun j => expansion (deg j)
  have unit (y) : ∑ j, ‖multi (terms I t) (a j) (bit y)‖ ^ 2 = 1 := by
    simp only [repr, total, hv]
  let coeff (j) := ∑ α ∈ modes e t, ‖collect e t (a j) α‖ ^ 2
  have each (x) (hx : x ∈ C) (j) : ‖f j (Y x)‖ ^ 2 ≤ B * coeff j := by
    rw [← repr]
    exact coordinate e (a j) (Y x) (net x) (exactOn x hx) B (size x hx)
  calc
    _ ≤ ∑ x ∈ C, ∑ j, if decode (out j) = x then B * coeff j else 0 := by
      refine sum_le_sum fun x hx => ?_
      rw [prob]
      refine sum_le_sum fun j _ => ?_
      split
      · exact each x hx j
      · exact le_rfl
    _ ≤ ∑ x, ∑ j, if decode (out j) = x then B * coeff j else 0 := by
      refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_
      exact sum_nonneg fun j _ => ite_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)) le_rfl
    _ = B * ∑ j, coeff j := by
      rw [sum_comm, mul_sum]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (energy e a unit) (Nat.cast_nonneg _)

end Theory.SubstringMass
