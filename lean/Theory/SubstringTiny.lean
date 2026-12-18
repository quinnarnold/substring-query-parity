module
public import Theory.SubstringRare
public import Theory.SubstringBoost
public import Theory.SubstringBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Quantum and polynomial upper bounds for every positive advantage

For any known Boolean predicate of the hidden word we use the same
finite workspace for exact reconstruction and for the two small-advantage
procedures. The procedures in the mixture have different initial states.
One supplies advantage on the inputs with a unique initial prefix, the
other on all remaining inputs. Their equal mixture meets the required
advantage on every hidden word.

The accepting event is the output bit being one. Its polynomial agrees
on the full Boolean cube of substring answers and has twice the query
budget as a degree bound.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTiny

open Theory.SubstringQuantum Theory.SubstringParity Theory.SubstringPrefix
  Theory.SubstringUpper Theory.SubstringBlock Theory.SubstringBudget
open scoped Classical

variable {n a b t : ℕ} {γ : ℝ}

/-- One workspace suffices for all the widths selected at a given
word length. No workspace bound is imposed by the query model. -/
abbrev Workspace (n : ℕ) := X n ⊕ J n n

private def start (n : ℕ) : Register (Question n) (Workspace n) :=
  («prefix» (fun _ : Fin n => false) 0, false, .inl (false, fun _ => false))

/-! ## Exact reconstruction followed by evaluating the predicate -/

private def classify (f : Word n → Bool) : Search n → Tree (Question n) Bool
  | .leaf x => .leaf (f x)
  | .branch q yes no => .branch q (classify f yes) (classify f no)

private theorem classify_depth (f : Word n → Bool) (d : Search n) :
    (classify f d).depth = d.depth := by
  induction d with
  | leaf => rfl
  | branch _ _ _ yes no => rw [classify, Tree.depth, Tree.depth, yes, no]

private theorem classify_run (f : Word n → Bool) (d : Search n) (y : Question n → Bool) :
    (classify f d).run y = f (d.run y) := by
  induction d with
  | leaf => rfl
  | branch _ _ _ yes no => rw [classify, Tree.run, Tree.run, yes, no, apply_ite f]

private theorem exact_predicate (f : Word n → Bool) :
    ∃ p : Procedure (Question n) (Workspace n) Bool (2*n),
      ∀ x, p.prob (ket (start n)) (oracle x) (· = f x) = 1 := by
  have depth : (classify f (reconstruct n)).depth ≤ 2*n :=
    (classify_depth _ _).trans_le (reconstruct_depth n)
  refine ⟨(classify f (reconstruct n)).compile (start n) depth, fun x => ?_⟩
  rw [Tree.prob_compile, classify_run, reconstruct_correct]
  simp

/-! ## Mixing two procedures on complementary classes of words -/

private theorem prob_bits (p : Procedure (Question n) (Workspace n) Bool t)
    (v : State (Question n) (Workspace n)) (hv : mass v = 1) (y : Question n → Bool) :
    p.prob v y (· = true) + p.prob v y (· = false) = 1 := by
  have h : (fun b : Bool => ¬ b = true) = (· = false) := by
    funext b
    cases b <;> simp
  simpa only [h, hv] using p.prob_compl v y (· = true)

private def embed (h : b ≤ n) : J n b ↪ Workspace n :=
  ((Function.Embedding.refl (Word n)).sumMap
    ((Fin.castLEEmb h).prodMap (.refl _))).trans .inr

private theorem ordinary (ht : 0 < t) (hb : 0 < b)
    (fit : a+t*b = n) (gain : 4*γ*(2:ℝ)^n ≤ (Real.sqrt b)^t) (f : Word n → Bool) :
    ∃ p : Procedure (Question n) (Workspace n) Bool t, ∃ v, mass v = 1 ∧
      ∀ x, 1/2 + (if Exceptional a x then 0 else 2*γ) ≤
        p.prob v (oracle x) (· = f x) := by
  have hbn : b ≤ n := (Nat.le_mul_of_pos_left b ht).trans (by omega)
  obtain ⟨p, v, hv, hp⟩ := SubstringBoost.boost .inl (embed hbn) hb ht fit.symm f
  have rate : 2*γ ≤ (Real.sqrt b)^t / (2*(2:ℝ)^n) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [gain]
  refine ⟨p, v, hv, fun x => ?_⟩
  have acc := hp x
  have total := prob_bits p v hv (oracle x)
  by_cases hx : Exceptional a x <;> cases hf : f x <;>
    simp only [hx, hf, Bool.false_eq_true, ↓reduceIte] at acc ⊢ <;> linarith

/-- The mixture needs only t queries. The one-query branch has t as
its permitted budget and may stop early. -/
private theorem combined (hγ : 0 < γ) (ht : 0 < t) (hb : 0 < b) (fit : a+t*b = n)
    (gain : 4*γ*(2:ℝ)^n ≤ (Real.sqrt b)^t)
    (rare : 4*γ*(n:ℝ)*(2:ℝ)^(n-a) ≤ 1) (f : Word n → Bool) :
    ∃ p : Procedure (Question n) (Workspace n) Bool t, ∃ v, mass v = 1 ∧
      ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (· = f x) := by
  obtain ⟨p, v, hv, hp⟩ := ordinary ht hb fit gain f
  obtain ⟨q, hq⟩ := SubstringRare.rare ht (by omega : a ≤ n) hγ rare (start n) f
  obtain ⟨r, w, hw, hr⟩ := SubstringTransfer.mix p q v (ket (start n)) hv (mass_ket _)
  refine ⟨r, w, hw, fun x => ?_⟩
  rw [hr]
  have h₁ := hp x
  have h₂ := hq x
  by_cases hx : Exceptional a x <;> simp only [hx, ↓reduceIte] at h₁ h₂ <;> linarith

/-- Quantum query bound. The procedure and normalized
state are fixed before the hidden word is supplied. The budget is a
worst-case bound on calls to the substring bit oracle. -/
theorem quantum (f : Word n → Bool) (γ : ℝ) (hγ : 0 < γ) (half : γ ≤ 1/2) :
    ∃ t : ℕ, (t:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) ∧
      ∃ p : Procedure (Question n) (Workspace n) Bool t, ∃ v, mass v = 1 ∧
        ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (· = f x) := by
  rcases SubstringBudget.quantum (n := n) hγ half with small |
    ⟨t, b, a, ht, hb, fit, gain, rare, cost⟩
  · obtain ⟨p, hp⟩ := exact_predicate f
    refine ⟨2*n, by simpa using small, p, ket (start n), mass_ket _, fun x => ?_⟩
    rw [hp]
    linarith
  · exact ⟨t, cost, combined hγ ht hb fit gain rare f⟩

/-- Degree bound. The acceptance polynomial stays in
the unit interval on every Boolean array, even if no word realizes it. -/
theorem polynomial (f : Word n → Bool) (γ : ℝ) (hγ : 0 < γ) (half : γ ≤ 1/2) :
    ∃ P : MvPolynomial (Question n) ℝ,
      (P.totalDegree:ℝ) ≤ 100000000 * (1 + L n γ / u n γ) ∧
      (∀ y, 0 ≤ atBits P y ∧ atBits P y ≤ 1) ∧
      ∀ x, |atBits P (oracle x) - (if f x then (1:ℝ) else 0)| ≤ 1/2 - γ := by
  obtain ⟨t, cost, p, v, hv, success⟩ := quantum f γ hγ half
  obtain ⟨P, degree, repr, bounded⟩ := p.acceptance v hv (· = true)
  refine ⟨P, ?_, bounded, fun x => ?_⟩
  · have h : (P.totalDegree:ℝ) ≤ 2*t := by exact_mod_cast degree
    linarith only [h, cost]
  · have hx := success x
    have total := prob_bits p v hv (oracle x)
    obtain ⟨lo, hi⟩ := bounded (oracle x)
    rw [repr] at lo hi ⊢
    rw [abs_le]
    cases hf : f x <;> rw [hf] at hx <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      constructor <;> linarith

end Theory.SubstringTiny
end
end
