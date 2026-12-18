module
public import Theory.SubstringPairs

/-! Theorem 1, degree lower bound. Only the proof uses project definitions. -/

public section
open scoped Classical

theorem Theory.SubstringPaper.degreeLowerBound {a : ℝ} (ha : 0 < a) (half : a < 1/2) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ γ : ℝ, (2:ℝ)^(-a*n) ≤ γ → γ ≤ 1/2 →
      let ε := 1/2 - γ
      let Q := Σ l : Fin (n+1), Fin l.val → Bool
      let occurs (x : Fin n → Bool) (q : Q) := decide
        (∃ i : ℕ, ∃ h : i + q.1.val ≤ n, ∀ j : Fin q.1.val, x ⟨i + j.val, by omega⟩ = q.2 j)
      let parity (x : Fin n → Bool) : ℝ :=
        if (∑ i, if x i then (1 : ZMod 2) else 0) = 0 then 0 else 1
      ∀ P : MvPolynomial Q ℝ,
        let value (y : Q → Bool) := MvPolynomial.eval (fun q => if y q then (1:ℝ) else 0) P
        (∀ y, -ε ≤ value y ∧ value y ≤ 1+ε) →
        (∀ x, |value (occurs x) - parity x| ≤ ε) → c*n < (P.totalDegree : ℝ) :=
  ⟨Theory.SubstringReduction.c a, Theory.SubstringReduction.c_pos half,
    Theory.SubstringReduction.threshold a, fun _ hn _ lo hi =>
      Theory.SubstringPairs.degree ha half hn lo hi⟩

end
