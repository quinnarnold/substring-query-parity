module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Sym.Card
public import Theory.Routes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The finite parity bound for ordinary substring queries.

A bounded multilinear function on the Boolean cube extends to a controlled
complex polydisc. After bounded-size disjunctions of arbitrary monomials
are substituted, the squared norm of its collected coefficients has an
exponential bound depending only on the degree and disjunction size.
The proof uses finite phase averages, without assuming that an expansion
agrees with the original polynomial away from the unit torus.

The main result is pathIntervalBound. Its inputs include an abstract
representation by paths and intervals of records, with one literal per
edge, and the signed predictor with its pointwise margin. It proves the
energy bound, the cancellation of partial terms, the route uniqueness
step and the profile count. The construction of the binary word and
its query representation are outside the scope of this module. -/
@[expose] public section
noncomputable section
namespace Theory.SubstringCrux

open Finset Complex
open scoped ComplexConjugate

/-! ## Phase averaging -/

/-- Repeatedly average a function with a rotated copy to remove one
nonconstant term at a time. Each rotation may be chosen separately. -/
theorem removeModes {X A : Type*} [Mul X] (good : X → Prop)
    (inh : ∃ x, good x) (closed : ∀ x y, good x → good y → good (x * y))
    (f : A → X → ℂ) (mult : ∀ i x y, f i (x * y) = f i x * f i y)
    (s : Finset A) (c : A → ℂ) (z : ℂ) (K : ℝ)
    (flip : ∀ i ∈ s, ∃ w, good w ∧ f i w = -1)
    (bounded : ∀ w, good w → ‖z + ∑ i ∈ s, c i * f i w‖ ≤ K) :
    ‖z‖ ≤ K := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    obtain ⟨x,hx⟩ := inh
    simpa using bounded x hx
  | @insert i s hi ih =>
    obtain ⟨w, hw, he⟩ := flip i (mem_insert_self _ _)
    let c' : A → ℂ := fun j => (c j + c j * f j w) * (2 : ℂ)⁻¹
    refine ih c' (fun j hj => flip j (mem_insert_of_mem hj)) ?_
    intro x hx
    let P (y : X) := z + ∑ j ∈ insert i s, c j * f j y
    have avg : z + ∑ j ∈ s, c' j * f j x = (P x + P (w*x)) / 2 := by
      have eq : (∑ j ∈ s, c' j * f j x) =
          ((∑ j ∈ s, c j * f j x) + ∑ j ∈ s, c j * f j (w*x)) * (2 : ℂ)⁻¹ := by
        rw [← sum_add_distrib, sum_mul]
        apply sum_congr rfl
        intro j _
        dsimp only [c']
        rw [mult j w x]
        ring
      rw [eq]
      dsimp only [P]
      rw [sum_insert hi, sum_insert hi, mult i w x, he]
      ring
    rw [avg, norm_div, Complex.norm_ofNat]
    have h1 : ‖P x‖ ≤ K := bounded x hx
    have h2 : ‖P (w*x)‖ ≤ K := bounded _ (closed _ _ hw hx)
    linarith only [h1, h2, norm_add_le (P x) (P (w*x))]

theorem phaseFlip {n k : ℕ} (h : n ≠ k) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ n * conj (w ^ k) = -1 := by
  have aux (a b : ℕ) (h : b < a) :
      ∃ w : ℂ, ‖w‖ = 1 ∧ w ^ a * conj (w ^ b) = -1 := by
    let m := a - b
    have hm : 0 < m := Nat.sub_pos_of_lt h
    let w := Complex.exp (((Real.pi / (m : ℝ) : ℝ) : ℂ) * Complex.I)
    have hw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hw' : w ^ m = -1 := by
      unfold w
      rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast]
      have hn : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      rw [show (m : ℂ) * ((Real.pi : ℂ) / m * Complex.I) =
          (Real.pi : ℂ) * Complex.I by field_simp, Complex.exp_pi_mul_I]
    refine ⟨w,hw,?_⟩
    rw [show a = m + b from (Nat.sub_add_cancel h.le).symm, pow_add, hw',
        mul_assoc, Complex.mul_conj', norm_pow, hw]
    simp
  rcases lt_or_gt_of_ne h with hlt | hgt
  · obtain ⟨w, hw, he⟩ := aux k n hlt
    refine ⟨w, hw, ?_⟩
    simpa only [map_mul, starRingEnd_self_apply, map_neg, map_one, mul_comm]
      using congrArg (starRingEnd ℂ) he
  · exact aux n k hgt

/-- A circle bound controls each coefficient of a polynomial. -/
private theorem coeffBound (p : Polynomial ℂ) {K : ℝ}
    (h : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ K)
    (k : ℕ) (hk : k ∈ range (p.natDegree + 1)) : ‖p.coeff k‖ ≤ K := by
  let f (i : ℕ) (w : ℂ) := w^i * conj (w^k)
  have mult (i : ℕ) (x y : ℂ) : f i (x*y) = f i x * f i y := by
    simp only [f, mul_pow, map_mul]
    ring
  refine removeModes (fun w : ℂ => ‖w‖ = 1) ⟨1,norm_one⟩
    (fun x y hx hy => by rw [norm_mul, hx, hy, one_mul]) f mult
    ((range (p.natDegree + 1)).erase k) p.coeff _ _ ?_ ?_
  · exact fun i hi => phaseFlip (mem_erase.mp hi).1
  intro w hw
  have e : p.coeff k + ∑ i ∈ (range (p.natDegree + 1)).erase k, p.coeff i * f i w =
      p.eval w * conj (w ^ k) := by
    rw [Polynomial.eval_eq_sum_range, sum_mul, ← add_sum_erase _ _ hk]
    simp only [mul_assoc, Complex.mul_conj', norm_pow, hw, one_pow,
      Complex.ofReal_one, mul_one, f]
  rw [e, norm_mul, Complex.norm_conj, norm_pow, hw, one_pow, mul_one]
  exact h w hw

private theorem interiorBound (p : Polynomial ℂ) {K r : ℝ} (hK : 0 ≤ K)
    (h : ∀ w : ℂ, ‖w‖ = 1 → ‖p.eval w‖ ≤ K)
    (hr : 0 ≤ r) (hs : r ≤ 1/2) : ‖p.eval (r : ℂ)‖ ≤ 2*K := by
  have series (n : ℕ) : ∑ i ∈ range n, r^i ≤ 2 := by
    have hsum : 0 ≤ ∑ i ∈ range n, r^i := sum_nonneg fun _ _ => pow_nonneg hr _
    nlinarith only [geom_sum_mul r n, pow_nonneg hr n, mul_nonneg (sub_nonneg.mpr hs) hsum]
  rw [Polynomial.eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ range (p.natDegree + 1), K * r^i := by
      apply sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
      exact mul_le_mul_of_nonneg_right (coeffBound p h i hi) (pow_nonneg hr _)
    _ ≤ 2*K := by rw [← mul_sum, mul_comm 2]; exact mul_le_mul_of_nonneg_left (series _) hK

/-! ## Multilinear interpolation -/

variable {I : Type*}

/-- Multilinear query polynomial in its collected square-free expansion. -/
def multi (S : Finset (Finset I)) (a : Finset I → ℂ) (x : I → ℂ) : ℂ :=
  ∑ s ∈ S, a s * ∏ i ∈ s, x i

private theorem splitCoord [DecidableEq I] (S : Finset (Finset I)) (a : Finset I → ℂ)
    (x : I → ℂ) (i : I) :
    multi S a x =
      (1-x i)*multi S a (Function.update x i 0) +
      x i*multi S a (Function.update x i 1) := by
  unfold multi
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun s _ => ?_
  by_cases hi : i ∈ s
  · have tail (z : ℂ) :
        ∏ j ∈ s.erase i, Function.update x i z j = ∏ j ∈ s.erase i, x j :=
      prod_congr rfl fun j hj => Function.update_of_ne (mem_erase.mp hj).1 _ _
    rw [← mul_prod_erase s x hi, ← mul_prod_erase s (Function.update x i 0) hi,
      ← mul_prod_erase s (Function.update x i 1) hi, tail, tail, Function.update_self,
      Function.update_self]
    ring
  · have he (z : ℂ) : ∏ j ∈ s, Function.update x i z j = ∏ j ∈ s, x j :=
      prod_congr rfl fun j hj =>
        Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)) _ _
    rw [he, he]
    ring

/-- Vertex bounds automatically extend to the closed real unit cube. -/
theorem realCube [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℂ) (K : ℝ)
    (h : ∀ x : I → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ K)
    (y : I → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1) :
    ‖multi S a (fun i => (y i : ℂ))‖ ≤ K := by
  classical
  suffices aux : ∀ (s : Finset I) (x : I → ℝ), (∀ i, 0 ≤ x i ∧ x i ≤ 1) →
      (∀ i ∉ s, x i = 0 ∨ x i = 1) → ‖multi S a (fun i => (x i : ℂ))‖ ≤ K by
    exact aux univ y hy (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x _ hb
    apply h
    intro i
    rcases hb i (notMem_empty _) with h0 | h0 <;> simp [h0]
  | @insert i s hi ih =>
    intro x hx hb
    let u := fun i => (x i : ℂ)
    have step (z : ℝ) (hz : z = 0 ∨ z = 1) :
        ‖multi S a (Function.update u i (z : ℂ))‖ ≤ K := by
      have eq : Function.update u i (z : ℂ) = fun j => ↑(Function.update x i z j) := by
        funext j
        by_cases hj : j = i <;> simp [hj, u]
      rw [eq]
      apply ih
      · intro j
        by_cases hj : j = i
        · subst j; rw [Function.update_self]; rcases hz with rfl | rfl <;> simp
        · rw [Function.update_of_ne hj]; exact hx j
      · intro j hj
        by_cases hji : j = i
        · subst j; rw [Function.update_self]; exact hz
        · rw [Function.update_of_ne hji]
          exact hb j (by simp [hji, hj])
    have h0 : ‖multi S a (Function.update u i 0)‖ ≤ K := by
      simpa using step 0 (Or.inl rfl)
    have h1 : ‖multi S a (Function.update u i 1)‖ ≤ K := by
      simpa using step 1 (Or.inr rfl)
    rw [splitCoord S a u i]
    apply (norm_add_le _ _).trans
    have h2 : ‖1-u i‖ = 1-x i := by
      change ‖1 - (x i : ℂ)‖ = _
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hx i).2)]
    have h3 : ‖u i‖ = x i := by
      change ‖(x i : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hx i).1]
    rw [norm_mul, norm_mul, h2, h3]
    apply (add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr (hx i).2))
      (mul_le_mul_of_nonneg_left h1 (hx i).1)).trans
    exact le_of_eq (by ring)

/-! ## A Laurent substitution for all degrees at once -/

open Polynomial

/-- The polynomial below agrees on the unit circle with a point of the
real interval [0,1] multiplied by the phase. -/
private def arc (a : ℂ) : Polynomial ℂ :=
  C (1/2) * X + C a * X ^ 2 + C (conj a)

private theorem arc_eval (a w : ℂ) :
    (arc a).eval w = (1/2)*w + a*w^2 + conj a := by
  simp [arc]

private theorem arc_circle {a w : ℂ} (ha : ‖a‖ ≤ 1/4) (hw : ‖w‖ = 1) :
    ∃ y : ℝ, (0 ≤ y ∧ y ≤ 1) ∧ (arc a).eval w = w*(y : ℂ) := by
  have hre : |(a*w).re| ≤ 1/4 := by
    exact (Complex.abs_re_le_norm _).trans (by simpa only [norm_mul, hw, mul_one] using ha)
  refine ⟨1/2 + 2*(a*w).re, ⟨by linarith [(abs_le.mp hre).1],
    by linarith [(abs_le.mp hre).2]⟩, ?_⟩
  rw [arc_eval, Complex.ofReal_add, ← Complex.add_conj, map_mul]
  have hu : w * conj w = 1 := by simp [Complex.mul_conj', hw]
  push_cast
  linear_combination -(conj a) * hu

private theorem arc_point {r : ℝ} (hr : 0 ≤ r) (hs : r ≤ 1/2)
    (z : ℂ) (hz : r*‖z-1/2‖ ≤ 1/8) :
    ∃ a : ℂ, ‖a‖ ≤ 1/4 ∧ (arc a).eval (r : ℂ) = (r : ℂ)*z := by
  let b := z-1/2
  let a := (r : ℂ)*(conj b - (r : ℂ)^2*b) / (1-(r : ℂ)^4)
  have h2 : r^2 ≤ 1/4 := by nlinarith
  have h4 : r^4 ≤ 1/16 := by nlinarith [sq_nonneg (r^2), sq_le_sq' (by nlinarith : -(1/4:ℝ) ≤ r^2) h2]
  have hpos : 0 < 1-r^4 := by linarith
  have hn : 1-(r : ℂ)^4 ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨a,?_,?_⟩
  · have hd : ‖1-(r : ℂ)^4‖ = 1-r^4 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos.le]
    dsimp only [a]
    rw [norm_div, hd, div_le_iff₀ hpos, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hr).trans
    rw [Complex.norm_conj, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr]
    have hb : r * ‖b‖ ≤ 1/8 := hz
    nlinarith only [hb, h4, mul_le_mul_of_nonneg_left h2 (mul_nonneg hr (norm_nonneg b))]
  · rw [arc_eval]
    dsimp only [a]
    simp only [map_div₀, map_mul, map_pow, map_sub, map_one,
      Complex.conj_ofReal, starRingEnd_self_apply]
    field_simp
    dsimp only [b]
    ring

private def liftPoly (S : Finset (Finset I)) (a : Finset I → ℂ) (d : ℕ) (u : I → ℂ) :
    Polynomial ℂ :=
  ∑ s ∈ S, C (a s) * X ^ (d-s.card) * ∏ i ∈ s, arc (u i)

private theorem lift_eval (S : Finset (Finset I)) (a : Finset I → ℂ) (d : ℕ)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (u x : I → ℂ) (w : ℂ)
    (h : ∀ i, (arc (u i)).eval w = w * x i) :
    (liftPoly S a d u).eval w = w^d * multi S a x := by
  rw [liftPoly, Polynomial.eval_finsetSum, multi, mul_sum]
  refine sum_congr rfl fun s hs => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_prod, h, prod_mul_distrib, prod_const]
  rw [show d = d-s.card+s.card from (Nat.sub_add_cancel (hdeg s hs)).symm] -- avoid cancelling at zero
  rw [Nat.add_sub_cancel, pow_add]
  ring

/-- A dimension-free bound on the entire complex polydisc. The
hypothesis only involves the Boolean vertices and the monomial sizes. -/
theorem polydisc [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℂ)
    (d : ℕ) (hdeg : ∀ s ∈ S, s.card ≤ d) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ x : I → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ K)
    (R : ℝ) (hR : 0 ≤ R) (z : I → ℂ) (hz : ∀ i, ‖z i‖ ≤ R) :
    ‖multi S a z‖ ≤ 2*K*(8*(R+1))^d := by
  classical
  let r := (8*(R+1))⁻¹
  have hp : 0 < 8*(R+1) := by linarith
  have hr : 0 < r := inv_pos.mpr hp
  have hs : r ≤ 1/2 := by
    unfold r
    rw [← one_div, div_le_iff₀ hp]
    linarith
  have small (i : I) : r*‖z i-1/2‖ ≤ 1/8 := by
    unfold r
    rw [← div_eq_inv_mul, div_le_iff₀ hp]
    apply (norm_sub_le _ _).trans
    rw [norm_div, norm_one, Complex.norm_ofNat]
    linarith [hz i]
  choose u su hu using fun i => arc_point hr.le hs (z i) (small i)
  have circle (w : ℂ) (hw : ‖w‖ = 1) : ‖(liftPoly S a d u).eval w‖ ≤ K := by
    choose y hy he using fun i => arc_circle (su i) hw
    rw [lift_eval S a d hdeg u (fun i => (y i : ℂ)) w he, norm_mul,
      norm_pow, hw, one_pow, one_mul]
    exact realCube S a K h y hy
  have hv := interiorBound (liftPoly S a d u) hK circle hr.le hs
  rw [lift_eval S a d hdeg u z (r : ℂ) hu, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr.le] at hv
  unfold r at hv
  rw [inv_pow, ← div_eq_inv_mul] at hv
  exact (div_le_iff₀ (pow_pos hp d)).mp hv

/-! ## Finite torus bounds for the edge variables -/

variable {E : Type*} [Fintype E]

/-- The exponent of an edge can be larger than one. -/
def edgeTerm (e : E → ℕ) (z : E → ℂ) : ℂ := ∏ i, z i ^ e i

theorem termMul (e : E → ℕ) (x y : E → ℂ) :
    edgeTerm e (x*y) = edgeTerm e x * edgeTerm e y := by
  simp only [edgeTerm, Pi.mul_apply, mul_pow, prod_mul_distrib]

theorem termUnit (e : E → ℕ) {z : E → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    ‖edgeTerm e z‖ = 1 := by
  simp [edgeTerm, norm_prod, norm_pow, hz]

theorem termFlip {e f : E → ℕ} (h : e ≠ f) :
    ∃ z : E → ℂ, (∀ i, ‖z i‖ = 1) ∧ edgeTerm e z * conj (edgeTerm f z) = -1 := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ f i := by
    by_contra! hh
    exact h (funext hh)
  obtain ⟨w, hw, he⟩ := phaseFlip hi
  let z : E → ℂ := Function.update (fun _ => 1) i w
  have hz (j : E) : ‖z j‖ = 1 := by
    by_cases hj : j = i <;> simp [z, hj, hw]
  have eq (a : E → ℕ) : edgeTerm a z = w ^ a i := by
    rw [edgeTerm, prod_eq_single_of_mem i (mem_univ _)]
    · simp [z]
    · intro j _ hj
      simp [z, hj]
  refine ⟨z,hz,?_⟩
  rw [eq, eq]
  exact he

/-- A finite phase-averaging proof of the torus inequality. The collected
exponents are a set rather than a list, so distinct exponents can be
separated by changing the phase of a single edge. -/
theorem torus (S : Finset (E → ℕ)) (c : (E → ℕ) → ℂ) (K : ℝ)
    (bounded : ∀ z : E → ℂ, (∀ i, ‖z i‖ = 1) →
      ‖∑ e ∈ S, c e * edgeTerm e z‖ ≤ K) :
    ∑ e ∈ S, ‖c e‖ ^ 2 ≤ K ^ 2 := by
  classical
  let f (p : (E → ℕ) × (E → ℕ)) (z : E → ℂ) :=
    edgeTerm p.1 z * conj (edgeTerm p.2 z)
  let a (p : (E → ℕ) × (E → ℕ)) := c p.1 * conj (c p.2)
  have mult (p) (x y : E → ℂ) : f p (x*y) = f p x * f p y := by
    simp only [f, termMul, map_mul]
    ring
  let t := ∑ e ∈ S, ‖c e‖ ^ 2
  have ht : 0 ≤ t := sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖(t : ℂ)‖ = t := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  change t ≤ K ^ 2
  rw [← hnorm]
  refine removeModes (fun z : E → ℂ => ∀ i, ‖z i‖ = 1) ⟨1, by simp⟩
    (fun x y hx hy i => by simp [hx, hy]) f mult
    S.offDiag a _ _ (fun p hp => termFlip (mem_offDiag.mp hp).2.2) ?_
  intro z hz
  let v := ∑ e ∈ S, c e * edgeTerm e z
  have diag : (t : ℂ) = ∑ p ∈ S.diag, a p * f p z := by
    unfold t
    rw [sum_diag, Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [a, f, Complex.mul_conj', termUnit _ hz, Complex.ofReal_one,
      one_pow, mul_one, Complex.ofReal_pow]
  have expansion : (∑ p ∈ S ×ˢ S, a p * f p z) = v * conj v := by
    dsimp only [v]
    rw [sum_product, map_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [f, a, map_mul]
    ring
  rw [diag, ← sum_union (disjoint_diag_offDiag S), diag_union_offDiag,
    expansion, norm_mul, Complex.norm_conj, ← pow_two]
  exact pow_le_pow_left₀ (norm_nonneg _) (bounded z hz) 2

/-! ## Substituting a disjunction for each ordinary query -/

variable {J : Type*}

/-- A disjunction of monomials in the edge variables. Indexing the
alternatives separately allows two of them to give the same monomial. -/
def query (s : Finset J) (e : J → E → ℕ) (z : E → ℂ) : ℂ :=
  1 - ∏ j ∈ s, (1 - edgeTerm (e j) z)

theorem queryBound (s : Finset J) (e : J → E → ℕ) {b : ℕ} (hc : s.card ≤ b)
    (z : E → ℂ) (hz : ∀ i, ‖z i‖ = 1) : ‖query s e z‖ ≤ 1 + 2^b := by
  unfold query
  apply (norm_sub_le _ _).trans
  rw [norm_one, norm_prod]
  refine add_le_add le_rfl ?_
  calc
    _ ≤ ∏ _j ∈ s, (2 : ℝ) := by
      apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j _
      apply (norm_sub_le _ _).trans
      rw [norm_one, termUnit _ hz]
      norm_num
    _ ≤ 2 ^ b := by
      rw [prod_const]
      exact pow_le_pow_right₀ (by norm_num) hc

/-- The analytic bound used after substituting the ordinary query
expressions in the parity proof. Here I indexes queries, J indexes
alternatives in a disjunction, and E indexes possible network edges.
The signed predictor has modulus at most two at every Boolean vertex.
The expansion hypothesis is a polynomial identity on the unit torus,
with A the set of collected exponent vectors. No bound is imposed on
the length of a path or on the degree in the edge variables. -/
theorem queryEnergy [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℂ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ 2)
    (b : ℕ) (alternatives : I → Finset J) (e : I → J → E → ℕ)
    (small : ∀ i, (alternatives i).card ≤ b)
    (A : Finset (E → ℕ)) (c : (E → ℕ) → ℂ)
    (expansion : ∀ z : E → ℂ, (∀ i, ‖z i‖ = 1) →
       (∑ α ∈ A, c α * edgeTerm α z) =
        multi S a (fun i => query (alternatives i) (e i) z)) :
    ∑ α ∈ A, ‖c α‖ ^ 2 ≤ ((32*(2+2^b) : ℝ)^d)^2 := by
  apply torus
  intro z hz
  rw [expansion z hz]
  apply (polydisc S a d hdeg 2 (by norm_num) bounded (1+2^b) (by positivity)
    _ (fun i => queryBound _ _ (small i) z hz)).trans
  calc
    _ ≤ (4 : ℝ)^d * (8*((1+2^b)+1))^d := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [show (2 : ℝ)*2 = 4 by norm_num]
      exact le_self_pow₀ (by norm_num) (Nat.ne_of_gt hd)
    _ = _ := by rw [← mul_pow]; congr 1; ring


/-! ## Collecting equal edge exponents -/

/-- A description names at most n individual alternatives, with repeats.
Each alternative can itself specify many edges and long intervals. -/
def Described (D : I → Finset J) (e : I → J → E → ℕ) (n : ℕ) (α : E → ℕ) : Prop :=
  ∃ L : List (I × J), L.length ≤ n ∧ (∀ p ∈ L, p.2 ∈ D p.1) ∧
    (L.map fun p => e p.1 p.2).sum = α

def Collected (D : I → Finset J) (e : I → J → E → ℕ) (n : ℕ)
    (f : (E → ℂ) → ℂ) : Prop :=
  ∃ (A : Finset (E → ℕ)) (c : (E → ℕ) → ℂ),
    (∀ α ∈ A, Described D e n α) ∧
    ∀ z, (∑ α ∈ A, c α * edgeTerm α z) = f z

namespace Collected
variable {D : I → Finset J} {e : I → J → E → ℕ} {n m : ℕ}
    {f g : (E → ℂ) → ℂ}

theorem enlarge (h : Collected D e n f) (hn : n ≤ m) : Collected D e m f := by
  obtain ⟨A, c, hw, hf⟩ := h
  refine ⟨A, c, ?_, hf⟩
  intro α hα
  obtain ⟨L, hl, hc, he⟩ := hw α hα
  exact ⟨L, hl.trans hn, hc, he⟩

theorem constant (a : ℂ) : Collected D e n (fun _ => a) := by
  refine ⟨{0}, fun _ => a, ?_, fun z => by simp [edgeTerm]⟩
  intro α hα
  rw [mem_singleton.mp hα]
  exact ⟨[], by simp⟩

theorem single {i : I} {j : J} (h : j ∈ D i) :
    Collected D e 1 (edgeTerm (e i j)) := by
  refine ⟨{e i j}, fun _ => 1, ?_, fun z => by simp⟩
  intro α hα
  rw [mem_singleton.mp hα]
  exact ⟨[(i, j)], by simp [h]⟩

theorem add (hf : Collected D e n f) (hg : Collected D e n g) :
    Collected D e n (fun z => f z + g z) := by
  classical
  obtain ⟨A, a, ha, hf⟩ := hf
  obtain ⟨B, b, hb, hg⟩ := hg
  refine ⟨A ∪ B, fun α => (if α ∈ A then a α else 0) + (if α ∈ B then b α else 0),
    fun α h => (mem_union.mp h).elim (ha α) (hb α), ?_⟩
  intro z
  have ua : (A ∪ B).filter (fun α => α ∈ A) = A := by ext; simp
  have ub : (A ∪ B).filter (fun α => α ∈ B) = B := by ext; simp
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul]
  rw [← sum_filter, ← sum_filter, ua, ub, hf, hg]

theorem oneSub (hf : Collected D e n f) :
    Collected D e n (fun z => 1 - f z) := by
  rw [show (fun z => 1 - f z) = (fun z => 1 + -(f z)) by funext; ring]
  refine add (constant 1) ?_
  obtain ⟨A, a, ha, hf⟩ := hf
  exact ⟨A, fun α => -a α, ha, fun z => by simp only [neg_mul, sum_neg_distrib, hf]⟩

theorem mul (hf : Collected D e n f) (hg : Collected D e m g) :
    Collected D e (n+m) (fun z => f z * g z) := by
  classical
  obtain ⟨A, a, ha, hf⟩ := hf
  obtain ⟨B, b, hb, hg⟩ := hg
  let p := fun x : (E → ℕ) × (E → ℕ) => x.1 + x.2
  let c := fun α => ∑ x ∈ A ×ˢ B with p x = α, a x.1 * b x.2
  refine ⟨(A ×ˢ B).image p, c, ?_, ?_⟩
  · intro α hα
    obtain ⟨⟨i,j⟩, hh, rfl⟩ := mem_image.mp hα
    obtain ⟨L, hL, hL', hL''⟩ := ha i (mem_product.mp hh).1
    obtain ⟨K, hK, hK', hK''⟩ := hb j (mem_product.mp hh).2
    exact ⟨L++K, by simpa using Nat.add_le_add hL hK,
      fun y hy => (List.mem_append.mp hy).elim (hL' y) (hK' y),
      by simp only [List.map_append, List.sum_append, hL'', hK'', p]⟩
  intro z
  have hm (x) (hx : x ∈ A ×ˢ B) : p x ∈ (A ×ˢ B).image p := mem_image_of_mem p hx
  dsimp only
  rw [← hf, ← hg, sum_mul_sum, ← sum_product']
  rw [← sum_fiberwise_of_maps_to hm]
  refine sum_congr rfl fun α _ => ?_
  unfold c
  rw [sum_mul]
  refine sum_congr rfl fun x hx => ?_
  rw [← (mem_filter.mp hx).2]
  simp only [p, edgeTerm, Pi.add_apply, pow_add, prod_mul_distrib]
  ring


theorem prodOf {T : Type*} (t : Finset T) (F : T → (E → ℂ) → ℂ)
    (h : ∀ i ∈ t, Collected D e n (F i)) :
    Collected D e (t.card*n) (fun z => ∏ i ∈ t, F i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [prod_empty, card_empty, zero_mul] using (constant (D := D) (e := e) (n := 0) 1)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi, Nat.succ_mul, Nat.add_comm]
    simp only [prod_insert hi]
    exact mul (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem sumOf {T : Type*} (t : Finset T) (F : T → (E → ℂ) → ℂ)
    (h : ∀ i ∈ t, Collected D e n (F i)) :
    Collected D e n (fun z => ∑ i ∈ t, F i z) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [sum_empty] using (constant (D := D) (e := e) (n := n) 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem substitution (S : Finset (Finset I)) (a : Finset I → ℂ)
    (d : ℕ) (hdeg : ∀ s ∈ S, s.card ≤ d) (b : ℕ) (small : ∀ i, (D i).card ≤ b) :
    Collected D e (d*b) (fun z => multi S a (fun i => query (D i) (e i) z)) := by
  have sub (i : I) : Collected D e b (query (D i) (e i)) := by
    refine oneSub (enlarge (prodOf (D i) (fun j z => 1-edgeTerm (e i j) z)
      (n := 1) (fun _ h => oneSub (single h))) ?_)
    simpa using small i
  refine sumOf S (fun s z => a s * ∏ i ∈ s, query (D i) (e i) z) ?_
  intro s hs
  refine enlarge (mul (constant (n := 0) (a s))
    (prodOf s (fun i => query (D i) (e i)) (fun i _ => sub i))) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right _ (hdeg _ hs)

end Collected

/-- Collection can be done without any additional hypothesis. Repetitions
of a given exponent are merged before taking its squared coefficient.
Every resulting exponent has a description using at most d*b alternatives. -/
theorem existsQueryExpansion [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℂ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ)
    (small : ∀ i, (D i).card ≤ b) :
    ∃ (A : Finset (E → ℕ)) (c : (E → ℕ) → ℂ),
      (∀ α ∈ A, Described D e (d*b) α) ∧
      (∀ z, (∑ α ∈ A, c α * edgeTerm α z) = multi S a (fun i => query (D i) (e i) z)) ∧
      (∑ α ∈ A, ‖c α‖ ^ 2) ≤ ((32*(2+2^b) : ℝ)^d)^2 := by
  obtain ⟨A, c, hA, he⟩ := Collected.substitution (e := e) S a d hdeg b small
  exact ⟨A, c, hA, he, queryEnergy S a d hd hdeg bounded b D e small A c (fun z _ => he z)⟩

/-! ## Evaluation on Boolean edge arrays -/

open scoped Classical

/-- A monomial is enabled precisely when every edge with positive
multiplicity is enabled. -/
def Enabled (x : E → Bool) (α : E → ℕ) : Prop := ∀ i, α i ≠ 0 → x i = true

/-- Ordinary query answers under the disjunction representation. -/
def answers (D : I → Finset J) (e : I → J → E → ℕ) (x : E → Bool) (i : I) : Bool :=
  decide (∃ j ∈ D i, Enabled x (e i j))

/-- A real predictor with Boolean inputs. -/
def predict (S : Finset (Finset I)) (a : Finset I → ℝ) (x : I → Bool) : ℝ :=
  ∑ s ∈ S, a s * ∏ i ∈ s, (if x i then (1 : ℝ) else 0)

def bit {T : Type*} (x : T → Bool) (i : T) : ℂ := if x i then 1 else 0

theorem enabledValue (x : E → Bool) (α : E → ℕ) :
    edgeTerm α (bit x) = if Enabled x α then 1 else 0 := by
  unfold edgeTerm
  split
  · rename_i h
    apply prod_eq_one
    intro i _
    by_cases hi : α i = 0
    · simp [hi]
    · simp [bit, h i hi]
  · rename_i h
    unfold Enabled at h
    push Not at h
    obtain ⟨i,hi,hx⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [bit, hx, hi])

/-- No extra constraints on the edge array are needed for the OR identity. -/
theorem queryBoolean (D : I → Finset J) (e : I → J → E → ℕ) (x : E → Bool) (i : I) :
    query (D i) (e i) (fun k => if x k then 1 else 0) =
      if answers D e x i then (1 : ℂ) else 0 := by
  change query (D i) (e i) (bit x) = _
  unfold query answers
  by_cases h : ∃ j ∈ D i, Enabled x (e i j)
  · rw [ite_eq_left (decide_eq_true_iff.mpr h)]
    obtain ⟨j, hj, he⟩ := h
    rw [prod_eq_zero hj (by rw [enabledValue, ite_eq_left he, sub_self]), sub_zero]
  · rw [ite_eq_right (mt decide_eq_true_iff.mp h)]
    rw [prod_eq_one, sub_self]
    intro j hj
    rw [enabledValue, ite_eq_right (fun he => h ⟨j, hj, he⟩), sub_zero]

theorem predictCast (S : Finset (Finset I)) (a : Finset I → ℝ) (x : I → Bool) :
    multi S (fun s => ↑(a s)) (bit x) = (predict S a x : ℂ) := by
  simp [multi, predict, bit, apply_ite Complex.ofReal]

/-- Real coefficients on enabled terms, as used in the finite counting
argument. This is a direct specialization of the complex estimate above. -/
theorem existsEnabledExpansion [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℝ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b) :
    ∃ (A : Finset (E → ℕ)) (c : (E → ℕ) → ℝ),
      (∀ α ∈ A, Described D e (d*b) α) ∧
      (∀ x, (∑ α ∈ A with Enabled x α, c α) = predict S a (answers D e x)) ∧
      (∑ α ∈ A, (c α)^2) ≤ ((32*(2+2^b) : ℝ)^d)^2 := by
  have hh (x : I → ℂ) (h : ∀ i, x i = 0 ∨ x i = 1) :
      ‖multi S (fun s => (a s : ℂ)) x‖ ≤ 2 := by
    let y := fun i => decide (x i = 1)
    have hx : x = bit y := by
      funext i
      rcases h i with hi | hi <;> simp [bit, y, hi]
    rw [hx, predictCast, Complex.norm_real, Real.norm_eq_abs]
    exact bounded y
  obtain ⟨A, c, hA, he, hc⟩ :=
    existsQueryExpansion S (fun s => ↑(a s)) d hd hdeg hh b D e small
  refine ⟨A, fun α => (c α).re, hA, ?_, le_trans ?_ hc⟩
  · intro x
    have hb : (fun i => query (D i) (e i) (bit x)) = bit (answers D e x) :=
      funext (queryBoolean D e x)
    have hx := he (bit x)
    rw [hb, predictCast] at hx
    apply_fun Complex.re at hx
    rw [Complex.re_sum, Complex.ofReal_re] at hx
    rw [sum_filter, ← hx]
    refine sum_congr rfl fun α _ => ?_
    rw [enabledValue]
    split <;> simp
  · apply sum_le_sum
    intro α _
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _)]
    exact Complex.abs_re_le_norm _

/-! ## Literal edges and parity -/

variable {W P : Type*} [Fintype W] [Fintype P]

/-- The product character of all switches. -/
def parity (s : W → Bool) : ℝ := ∏ i, (if s i then (-1 : ℝ) else 1)

/-- Each possible edge requires one particular value of its switch. -/
def network (label : E → W) (value : E → Bool) (s : W → Bool) (i : E) : Bool :=
  decide (s (label i) = value i)

private theorem paritySq (s : W → Bool) : (parity s)^2 = 1 := by
  rw [parity, ← prod_pow]
  refine prod_eq_one fun i _ => ?_
  split <;> norm_num

private def toggle (w : W) (s : W → Bool) : W → Bool := Function.update s w (!(s w))

private theorem toggleParity (w : W) (s : W → Bool) : parity (toggle w s) = -parity s := by
  have eq : (∏ i ∈ univ.erase w, if toggle w s i then (-1 : ℝ) else 1) =
      ∏ i ∈ univ.erase w, if s i then (-1 : ℝ) else 1 :=
    prod_congr rfl fun i hi => by
      rw [toggle, Function.update_of_ne (mem_erase.mp hi).1]
  unfold parity
  rw [← mul_prod_erase _ _ (mem_univ w), ← mul_prod_erase _ _ (mem_univ w), eq]
  cases hs : s w <;> simp [toggle, hs]

private theorem parityCancel (w : W) (h : (W → Bool) → Prop)
    (inv : ∀ s, h (toggle w s) ↔ h s) :
    (∑ s, if h s then parity s else 0) = 0 := by
  let f := fun s => if h s then parity s else 0
  have invol : Function.Involutive (toggle w) := by
    intro s
    simp [toggle, Function.update_idem, Function.update_eq_self]
  have neg : ∑ s, f s = ∑ s, -(f s) := by
    refine Fintype.sum_bijective (toggle w) invol.bijective f (fun s => -(f s)) ?_
    intro s
    by_cases hx : h s <;> simp [f, inv, toggleParity, hx]
  rw [sum_neg_distrib] at neg
  change (∑ s, f s) = 0
  linarith

/-- A missing switch gives zero parity correlation. If all switches
appear, there is at most one enabling assignment. The inequality
includes exponents with contradictory requirements. -/
theorem parityMass (label : E → W) (value : E → Bool) (α : E → ℕ) :
    (∑ s, if Enabled (network label value s) α then parity s else 0)^2 ≤
      ∑ s, if Enabled (network label value s) α then (1 : ℝ) else 0 := by
  let h (s : W → Bool) := Enabled (network label value s) α
  by_cases all : ∀ w, ∃ i, label i = w ∧ α i ≠ 0
  · by_cases any : ∃ s, h s
    · obtain ⟨s, hs⟩ := any
      have uniq (t : W → Bool) (ht : t ≠ s) : ¬h t := by
        intro hen
        apply ht
        funext w
        obtain ⟨i, rfl, hi⟩ := all w
        exact (decide_eq_true_iff.mp (hen i hi)).trans (decide_eq_true_iff.mp (hs i hi)).symm
      rw [sum_eq_single_of_mem s (mem_univ s) (fun t _ ht => ite_eq_right (uniq t ht)),
          sum_eq_single_of_mem s (mem_univ s) (fun t _ ht => ite_eq_right (uniq t ht)),
          ite_eq_left hs, ite_eq_left hs, paritySq]
    · have none (s) : ¬Enabled (network label value s) α := fun hs => any ⟨s,hs⟩
      simp [none]
  · push Not at all
    obtain ⟨w, hw⟩ := all
    have inv (s) : h (toggle w s) ↔ h s := by
      have eq (i : E) (hi : α i ≠ 0) :
          network label value (toggle w s) i = network label value s i := by
        have hne : label i ≠ w := fun h' => hi (hw i h')
        simp [network, toggle, hne]
      exact ⟨fun hh i hi => (eq i hi) ▸ hh i hi, fun hh i hi => (eq i hi).symm ▸ hh i hi⟩
    rw [parityCancel w h inv, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => by split <;> norm_num


/-! ## A signed sum over arbitrary finite settings -/

variable {X : Type*} [Fintype X]

/-- K controls the squared signed sum per enabling setting. For binary
switches with full parity it can be taken to be one. -/
def MassBound (net : X → E → Bool) (sign : X → ℝ) (K : ℝ) : Prop :=
  ∀ α, (∑ s, if Enabled (net s) α then sign s else 0)^2 ≤
    K * (∑ s, if Enabled (net s) α then (1 : ℝ) else 0)

theorem binary_mass (label : E → W) (value : E → Bool) :
    MassBound (network label value) parity 1 := by
  intro α
  rw [one_mul]
  exact parityMass label value α

omit [Fintype E] in
private theorem profileMass (net : X → E → Bool) (sign : X → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (mass : MassBound net sign K)
    (A : Finset (E → ℕ)) (profile : (E → ℕ) → P)
    (unique : ∀ s, Set.InjOn profile {α | α ∈ A ∧ Enabled (net s) α}) :
    (∑ α ∈ A, (∑ s, if Enabled (net s) α then sign s else 0)^2) ≤
      K * (Fintype.card X : ℝ) * (Fintype.card P : ℝ) := by
  apply (sum_le_sum (s := A) (fun α _ => mass α)).trans
  rw [← mul_sum, sum_comm, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk
  have card (s : X) :
      (∑ α ∈ A, if Enabled (net s) α then (1 : ℝ) else 0) ≤
        (Fintype.card P : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hc : (A.filter (Enabled (net s))).card ≤ (univ : Finset P).card := by
      refine card_le_card_of_injOn profile (fun _ _ => mem_univ _) ?_
      exact fun _ ha _ hb h => unique s (mem_filter.mp ha) (mem_filter.mp hb) h
    rw [card_univ] at hc
    exact_mod_cast hc
  apply (sum_le_sum (s := univ) (fun s _ => card s)).trans
  rw [sum_const, nsmul_eq_mul, card_univ]

omit [Fintype E] in
private theorem marginSum (net : X → E → Bool) (sign : X → ℝ) (A : Finset (E → ℕ))
    (c : (E → ℕ) → ℝ) (γ : ℝ)
    (margin : ∀ s, 2*γ ≤ sign s * ∑ α ∈ A with Enabled (net s) α, c α) :
    (Fintype.card X : ℝ) * (2*γ) ≤
      ∑ α ∈ A, (∑ s, if Enabled (net s) α then sign s else 0) * c α := by
  have h := sum_le_sum (s := univ) (fun s _ => margin s)
  rw [sum_const, nsmul_eq_mul, card_univ] at h
  apply h.trans_eq
  simp only [sum_filter, mul_sum, sum_mul, mul_ite, ite_mul, mul_zero, zero_mul]
  rw [sum_comm]


/-- Cauchy–Schwarz with the signed mass of each enabled monomial. -/
theorem signed_profile [Nonempty X] [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℝ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (net : X → E → Bool) (sign : X → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (mass : MassBound net sign K)
    (profile : (E → ℕ) → P)
    (unique : ∀ s, Set.InjOn profile
      {α | Described D e (d*b) α ∧ Enabled (net s) α})
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ sign s * predict S a (answers D e (net s))) :
    4*γ^2 * (Fintype.card X : ℝ) ≤
      K * (Fintype.card P : ℝ) * ((32*(2+2^b) : ℝ)^d)^2 := by
  obtain ⟨A, c, ha, he, hc⟩ := existsEnabledExpansion S a d hd hdeg bounded b D e small
  have inj (s) : Set.InjOn profile {α | α ∈ A ∧ Enabled (net s) α} := by
    intro α hα β hβ h
    exact unique s ⟨ha _ hα.1,hα.2⟩ ⟨ha _ hβ.1,hβ.2⟩ h
  have hm := marginSum net sign A c γ (fun s => by rw [he]; exact margin s)
  have hp := profileMass net sign K hk mass A profile inj
  have cs := sum_mul_sq_le_sq_mul_sq A
    (fun α => ∑ s, if Enabled (net s) α then sign s else 0) c
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card X : ℝ))
  calc
    _ = ((Fintype.card X : ℝ) * (2*γ))^2 := by ring
    _ ≤ _ := (pow_le_pow_left₀ (by positivity) hm 2).trans cs
    _ ≤ (K * (Fintype.card X : ℝ) * (Fintype.card P : ℝ)) * ((32*(2+2^b) : ℝ)^d)^2 :=
      mul_le_mul hp hc (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring


/-- The finite parity bound with no analytic or probabilistic premises.
The input assumptions are a bounded signed predictor, a disjunction of
at most b edge monomials per query, an edge label and orientation, a
profile map separating simultaneously enabled descriptions and a
pointwise signed margin. The exponent of two on the left is the
number of switches. -/
theorem profileBound [Fintype I] (S : Finset (Finset I)) (a : Finset I → ℝ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (label : E → W) (value : E → Bool) (profile : (E → ℕ) → P)
    (unique : ∀ s, Set.InjOn profile
      {α | Described D e (d*b) α ∧ Enabled (network label value s) α})
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ parity s * predict S a (answers D e (network label value s))) :
    4*γ^2 * (2 : ℝ)^(Fintype.card W) ≤
      (Fintype.card P : ℝ) * ((32*(2+2^b) : ℝ)^d)^2 := by
  have h := signed_profile S a d hd hdeg bounded b D e small
    (network label value) parity 1 zero_le_one (binary_mass label value)
    profile unique γ hγ margin
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,one_mul] using h

/-! ## Recovering a profile from endpoint balances -/

variable {V : Type}

/-- A nonterminal vertex has an outgoing edge. An edge whose destination
is none ends in the terminal layer and needs no further routing. -/
def balance (src : E → V) (dst : E → Option V) (α : E → ℕ) (v : V) : ℤ :=
  (∑ i with src i = v, (α i : ℤ)) - ∑ i with dst i = some v, (α i : ℤ)

private theorem routedSum (src : E → V) (x : E → Bool) (r : V → E)
    (source : ∀ v, src (r v) = v) (only : ∀ v i, src i = v → x i = true → i = r v)
    (f : E → ℤ) (off : ∀ i, x i ≠ true → f i = 0) (v : V) :
    (∑ i with src i = v, f i) = f (r v) := by
  rw [sum_eq_single_of_mem (r v) (mem_filter.mpr ⟨mem_univ _, source v⟩)]
  exact fun i hi hn => off i (fun hx => hn (only v i (mem_filter.mp hi).2 hx))

section Flow
variable [Fintype V]

private theorem balanceFlow (src : E → V) (dst : E → Option V) (x : E → Bool)
    (r : V → E) (source : ∀ v, src (r v) = v)
    (only : ∀ v i, src i = v → x i = true → i = r v)
    (α : E → ℕ) (ha : Enabled x α) :
    Theory.Routes.Flow (fun v => univ.filter fun u => dst (r u) = some v)
      (balance src dst α) (fun v => α (r v)) := by
  intro v
  have zero (i : E) (hi : x i ≠ true) : (α i : ℤ) = 0 :=
    by exact_mod_cast not_not.mp (fun h => hi (ha i h))
  have incoming : (∑ i with dst i = some v, (α i : ℤ)) =
      ∑ u with dst (r u) = some v, (α (r u) : ℤ) := by
    rw [sum_filter, sum_filter]
    have range (i : E) (_ : i ∈ univ) : src i ∈ (univ : Finset V) := mem_univ _
    rw [← sum_fiberwise_of_maps_to range]
    refine sum_congr rfl fun u _ => ?_
    exact routedSum src x r source only (fun i => if dst i = some v then (α i : ℤ) else 0)
      (fun i hi => by simp [zero i hi]) u
  rw [balance, incoming, sub_add_cancel]
  exact (routedSum src x r source only (fun i => (α i : ℤ)) zero v).symm

/-- In a deterministic layered network, equal balances determine the entire
exponent vector on the enabled edges. The layer recurrence is the theorem
in Theory.Routes. Disabled edges have multiplicity zero by definition. -/
theorem balanceUnique (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (x : E → Bool) (det : ∀ v, ∃! i, src i = v ∧ x i = true)
    {α β : E → ℕ} (ha : Enabled x α) (hb : Enabled x β)
    (eq : balance src dst α = balance src dst β) : α = β := by
  choose r hr using fun v => (det v).exists
  have source (v) : src (r v) = v := (hr v).1
  have only (v i) (hs : src i = v) (hi : x i = true) : i = r v :=
    (det v).unique ⟨hs, hi⟩ (hr v)
  have earlier (v) (u) (hu : u ∈ univ.filter fun t => dst (r t) = some v) :
      level u < level v := by
    simpa only [source] using forward (r u) v (mem_filter.mp hu).2
  have left := balanceFlow src dst x r source only α ha
  rw [eq] at left
  have count := Theory.Routes.unique level earlier left (balanceFlow src dst x r source only β hb)
  funext i
  by_cases hi : x i = true
  · rw [only (src i) i rfl hi]
    exact congrFun count (src i)
  · have za : α i = 0 := by_contra fun h => hi (ha i h)
    have zb : β i = 0 := by_contra fun h => hi (hb i h)
    exact za.trans zb.symm

end Flow

/-! ## Counting multisets of endpoints -/

variable {T : Type*}

/-- A fixed dictionary of integer vectors on nonterminal nodes records the
allowed endpoint contributions. Entries may be used with multiplicity. -/
def ShortBalance (src : E → V) (dst : E → Option V) (entry : T → V → ℤ)
    (k : ℕ) (α : E → ℕ) : Prop :=
  ∃ L : List T, L.length ≤ k ∧ (L.map entry).sum = balance src dst α

namespace ShortBalance

variable {src : E → V} {dst : E → Option V} {entry : T → V → ℤ}
    {α β : E → ℕ} {k n : ℕ}

theorem zero : ShortBalance src dst entry k 0 := by
  refine ⟨[], Nat.zero_le _, ?_⟩
  funext v
  simp [balance]

theorem enlarge (h : ShortBalance src dst entry k α) (le : k ≤ n) :
    ShortBalance src dst entry n α := by
  obtain ⟨L, hs, he⟩ := h
  exact ⟨L, hs.trans le, he⟩

theorem add (h : ShortBalance src dst entry k α) (g : ShortBalance src dst entry n β) :
    ShortBalance src dst entry (k+n) (α+β) := by
  obtain ⟨L, hs, he⟩ := h
  obtain ⟨K, ht, hf⟩ := g
  refine ⟨L++K, by simpa using Nat.add_le_add hs ht, ?_⟩
  rw [List.map_append, List.sum_append, he, hf]
  funext v
  simp only [Pi.add_apply, balance, Nat.cast_add, sum_add_distrib]
  ring

/-- The length budget for endpoint data adds across the selected
alternatives even if an edge occurs several times. -/
theorem ofDescribed {D : I → Finset J} {e : I → J → E → ℕ}
    (small : ∀ i, ∀ j ∈ D i, ShortBalance src dst entry k (e i j))
    (h : Described D e n α) : ShortBalance src dst entry (n*k) α := by
  obtain ⟨L, hl, hm, rfl⟩ := h
  apply enlarge _ (Nat.mul_le_mul_right k hl)
  clear hl
  induction L with
  | nil => exact zero
  | cons p L ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm, List.map_cons, List.sum_cons]
    exact (small p.1 p.2 (hm p (List.mem_cons_self ..))).add
      (ih fun q hq => hm q (List.mem_cons_of_mem _ hq))

def decode (entry : T → V → ℤ) (L : Sym (Option T) k) : V → ℤ :=
  (L.val.map (fun t => t.elim 0 entry)).sum

theorem profile (h : ShortBalance src dst entry k α) :
    ∃ L : Sym (Option T) k, decode entry L = balance src dst α := by
  obtain ⟨L, hs, he⟩ := h
  let K := L.map some ++ List.replicate (k-L.length) none
  have count : (K : Multiset (Option T)).card = k := by
    simp only [K, Multiset.coe_card, List.length_append, List.length_map,
      List.length_replicate, Nat.add_sub_of_le hs]
  refine ⟨⟨K, count⟩, ?_⟩
  unfold decode
  rw [Multiset.map_coe, Multiset.sum_coe]
  simp [K, List.map_map, Function.comp_def, he]

end ShortBalance

/-- Endpoint counting for arbitrary signed settings satisfying MassBound. -/
theorem signed_route [Nonempty X] [Fintype I] [Fintype V] [Fintype T]
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (net : X → E → Bool) (sign : X → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (mass : MassBound net sign K)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ net s i = true)
    (entry : T → V → ℤ) (k : ℕ)
    (cost : ∀ i, ∀ j ∈ D i, ShortBalance src dst entry k (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ sign s * predict S a (answers D e (net s))) :
    4*γ^2 * (Fintype.card X : ℝ) ≤
      K * ((Fintype.card T + d*b*k).choose (d*b*k) : ℝ) * ((32*(2+2^b) : ℝ)^d)^2 := by
  let P := Sym (Option T) (d*b*k)
  have prof (α) : ∃ p : P, Described D e (d*b) α →
      ShortBalance.decode entry p = balance src dst α := by
    by_cases h : Described D e (d*b) α
    · obtain ⟨p, hp⟩ := (ShortBalance.ofDescribed cost h).profile
      exact ⟨p, fun _ => hp⟩
    · exact ⟨Sym.replicate _ none, fun ha => False.elim (h ha)⟩
  choose profile hp using prof
  have unique (s) : Set.InjOn profile
      {α | Described D e (d*b) α ∧ Enabled (net s) α} := by
    intro α hα β hβ h
    apply balanceUnique src dst level forward _ (det s) hα.2 hβ.2
    rw [← hp α hα.1, ← hp β hβ.1, h]
  have hc : Fintype.card P = (Fintype.card T + d*b*k).choose (d*b*k) := by
    rw [show Fintype.card P = _ from Sym.card_sym_eq_choose _, Fintype.card_option,
      Nat.succ_add_sub_one]
  rw [← hc]
  exact signed_profile S a d hd hdeg bounded b D e small net sign K hk mass profile unique γ hγ margin

/-- The finite unanchored parity estimate in a deterministic layered
network. It suffices to specify at most k endpoint contributions per
alternative, chosen from a common alphabet T. The profile is produced here,
including padding by a zero symbol and the stars and bars count. -/
theorem routeBound [Fintype I] [Fintype V] [Fintype T]
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (label : E → W) (value : E → Bool)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ network label value s i = true)
    (entry : T → V → ℤ) (k : ℕ)
    (cost : ∀ i, ∀ j ∈ D i, ShortBalance src dst entry k (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ parity s * predict S a (answers D e (network label value s))) :
    4*γ^2 * (2 : ℝ)^(Fintype.card W) ≤
      ((Fintype.card T + d*b*k).choose (d*b*k) : ℝ) * ((32*(2+2^b) : ℝ)^d)^2 := by
  have h := signed_route S a d hd hdeg bounded b D e small
    (network label value) parity 1 zero_le_one (binary_mass label value)
    src dst level forward det entry k cost γ hγ margin
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,one_mul] using h

/-! ## The dictionary for paths and intervals of complete records -/

/-- The exponent vector of one edge. -/
def atom (i : E) (j : E) : ℕ := if i = j then 1 else 0

/-- A directed path with its edge multiplicities. All terminal endpoints
are identified since none contributes a stop at a nonterminal vertex. -/
inductive Path (src : E → V) (dst : E → Option V) :
    Option V → Option V → (E → ℕ) → Prop where
  | nil (u : Option V) : Path src dst u u 0
  | cons (i : E) {v : Option V} {α : E → ℕ} (h : Path src dst (dst i) v α) :
      Path src dst (some (src i)) v (atom i + α)

/-- An elementary piece is an individual path or the sum of one complete
path from each record address in a half-open interval [l,r). Repeated
addresses and different paths from the same address are permitted. -/
def Piece (src : E → V) (dst : E → Option V) (addr : ℕ → V) (N : ℕ)
    (α : E → ℕ) : Prop :=
  (∃ u v, Path src dst u v α) ∨
  ∃ (l r : ℕ) (p : ℕ → E → ℕ), l ≤ r ∧ r ≤ N ∧
    (∀ t ∈ Ico l r, Path src dst (some (addr t)) none (p t)) ∧
    (∑ t ∈ Ico l r, p t) = α

/-- A monomial may use a bounded number of elementary pieces. -/
def Pieces (src : E → V) (dst : E → Option V) (addr : ℕ → V) (N k : ℕ)
    (α : E → ℕ) : Prop :=
  ∃ L : List (E → ℕ), L.length ≤ k ∧
    (∀ p ∈ L, Piece src dst addr N p) ∧ L.sum = α

private def balanceHom (src : E → V) (dst : E → Option V) : (E → ℕ) →+ (V → ℤ) where
  toFun := balance src dst
  map_zero' := by funext v; simp [balance]
  map_add' := by
    intro α β
    funext v
    simp only [Pi.add_apply, balance, Nat.cast_add, sum_add_distrib]
    ring

def spot (v : Option V) (u : V) : ℤ := if v = some u then 1 else 0

private theorem pathBalance {src : E → V} {dst : E → Option V}
    {u v : Option V} {α : E → ℕ} (h : Path src dst u v α) :
    balanceHom src dst α = spot u - spot v := by
  induction h with
  | nil => rw [map_zero, sub_self]
  | @cons i v α _ ih =>
    have unit : balanceHom src dst (atom i) = spot (some (src i)) - spot (dst i) := by
      change balance src dst (atom i) = _
      funext w
      simp only [balance, atom, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_ite_eq,
        mem_filter, mem_univ, true_and, Pi.sub_apply, spot, Option.some.injEq]
    rw [map_add, unit, ih, sub_add_sub_cancel]

def boundary (addr : ℕ → V) (N : ℕ) : Option V ⊕ Fin (N+1) → V → ℤ :=
  Sum.elim spot (fun r => ∑ t ∈ range r.val, spot (some (addr t)))

def signedBoundary (addr : ℕ → V) (N : ℕ)
    (t : Bool × (Option V ⊕ Fin (N+1))) : V → ℤ :=
  if t.1 then boundary addr N t.2 else -boundary addr N t.2

private theorem pieceBalance {src : E → V} {dst : E → Option V}
    {addr : ℕ → V} {N : ℕ} {α : E → ℕ} (h : Piece src dst addr N α) :
    ShortBalance src dst (signedBoundary addr N) 2 α := by
  suffices ∃ u v, balanceHom src dst α = boundary addr N u - boundary addr N v by
    obtain ⟨u, v, eq⟩ := this
    refine ⟨[(true,u), (false,v)], le_rfl, ?_⟩
    change _ = balanceHom src dst α
    simp [eq, signedBoundary, sub_eq_add_neg]
  rcases h with ⟨u, v, hv⟩ | ⟨l, r, p, hl, hr, hp, rfl⟩
  · exact ⟨Sum.inl u, Sum.inl v, pathBalance hv⟩
  · refine ⟨Sum.inr ⟨r, Nat.lt_succ_of_le hr⟩, Sum.inr ⟨l, Nat.lt_succ_of_le (hl.trans hr)⟩, ?_⟩
    have tip : (spot none : V → ℤ) = 0 := by funext i; simp [spot]
    rw [map_sum]
    calc
      _ = ∑ t ∈ Ico l r, spot (some (addr t)) := by
        refine sum_congr rfl fun t ht => ?_
        rw [pathBalance (hp t ht), tip, sub_zero]
      _ = _ := sum_Ico_eq_sub _ hl

theorem piecesBalance {src : E → V} {dst : E → Option V}
    {addr : ℕ → V} {N k : ℕ} {α : E → ℕ} (h : Pieces src dst addr N k α) :
    ShortBalance src dst (signedBoundary addr N) (k*2) α := by
  obtain ⟨L, hl, hp, rfl⟩ := h
  apply ShortBalance.enlarge _ (Nat.mul_le_mul_right 2 hl)
  clear hl
  induction L with
  | nil => exact ShortBalance.zero
  | cons p L ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm (L.length*2) 2, List.sum_cons]
    exact (pieceBalance (hp p (List.mem_cons_self ..))).add
      (ih fun q hq => hp q (List.mem_cons_of_mem _ hq))


/-- Endpoint counting for arbitrary signed settings satisfying MassBound. -/
theorem signed_intervals [Nonempty X] [Fintype I] [Fintype V]
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (net : X → E → Bool) (sign : X → ℝ) (K : ℝ) (hk : 0 ≤ K)
    (mass : MassBound net sign K)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ net s i = true)
    (addr : ℕ → V) (N k : ℕ) (cost : ∀ i, ∀ j ∈ D i, Pieces src dst addr N k (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ sign s * predict S a (answers D e (net s))) :
    4*γ^2 * (Fintype.card X : ℝ) ≤
      K * ((2*(Fintype.card V + N + 2) + d*b*(k*2)).choose (d*b*(k*2)) : ℝ)
        * ((32*(2+2^b) : ℝ)^d)^2 := by
  have card : Fintype.card (Bool × (Option V ⊕ Fin (N+1))) = 2*(Fintype.card V + N + 2) := by
    rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin]
    ring
  rw [← card]
  exact signed_route S a d hd hdeg bounded b D e small net sign K hk mass src dst level forward det
    (signedBoundary addr N) (k*2) (fun i j hj => piecesBalance (cost i j hj)) γ hγ margin

/-- The finite inequality for a representation by individual paths and
intervals of complete records. Here W is the switch set, V indexes the
nonterminal vertices, N is the record count, b bounds the number of
alternatives per query, and k bounds the combined number of paths and
intervals per alternative. The binomial coefficient counts a single
multiset of signed endpoints, padded to length d*b*(k*2). -/
theorem pathIntervalBound [Fintype I] [Fintype V]
    (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (label : E → W) (value : E → Bool)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ network label value s i = true)
    (addr : ℕ → V) (N k : ℕ) (cost : ∀ i, ∀ j ∈ D i, Pieces src dst addr N k (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ parity s * predict S a (answers D e (network label value s))) :
    4*γ^2 * (2 : ℝ)^(Fintype.card W) ≤
      ((2*(Fintype.card V + N + 2) + d*b*(k*2)).choose (d*b*(k*2)) : ℝ)
        * ((32*(2+2^b) : ℝ)^d)^2 := by
  have h := signed_intervals S a d hd hdeg bounded b D e small
    (network label value) parity 1 zero_le_one (binary_mass label value)
    src dst level forward det addr N k cost γ hγ margin
  simpa only [Fintype.card_fun,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat,one_mul] using h

end Theory.SubstringCrux
