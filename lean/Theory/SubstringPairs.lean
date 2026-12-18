module
public import Theory.SubstringApply
public import Theory.SubstringCases

/-!
# Linear bounds for every fixed exponent below one half

The exponent a is fixed below one half. The coefficient and threshold
are the explicit functions of a in the manuscript. No assumptions about
a network or a representation of answers remain.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringPairs

open SubstringParity SubstringQuantum
open SubstringReduction (c threshold)

theorem representation : SubstringReduction.Representation :=
  SubstringApply.representation (fun l g w _ => SubstringCases.short l g w)

variable {a γ : ℝ} {n : ℕ}

/-- The degree lower bound at every sufficiently large integer length. -/
theorem degree (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (_half : γ ≤ 1/2)
    (p : MvPolynomial (Question n) ℝ)
    (global : ∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1+(1/2-γ))
    (approx : ∀ z, |atBits p (oracle z) - odd z| ≤ 1/2-γ) :
    c a * n < (p.totalDegree : ℝ) :=
  SubstringReduction.degree representation ha rateBound hn bias _half p global approx

variable {Z O : Type*} [Fintype Z] {t : ℕ}

/-- The parity problem in the finite adaptive quantum model. -/
theorem parity (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (half : γ ≤ 1/2)
    (p : Procedure (Question n) Z O t) (v : State (Question n) Z) (hv : mass v = 1)
    (decode : O → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun z => decode z = oddBit x)) :
    c a * n / 2 < (t : ℝ) :=
  SubstringReduction.parity representation ha rateBound hn bias half p v hv decode success

/-- The same lower bound for reconstructing the hidden word. -/
theorem reconstruction (ha : 0 < a) (rateBound : a < 1/2)
    (hn : threshold a ≤ n) (bias : (2:ℝ)^(-a*n) ≤ γ) (half : γ ≤ 1/2)
    (p : Procedure (Question n) Z O t) (v : State (Question n) Z) (hv : mass v = 1)
    (decode : O → Fin n → Bool)
    (success : ∀ x, 1/2 + γ ≤ p.prob v (oracle x) (fun z => decode z = x)) :
    c a * n / 2 < (t : ℝ) :=
  SubstringReduction.reconstruction representation ha rateBound hn bias half p v hv decode success

end Theory.SubstringPairs
end
end
