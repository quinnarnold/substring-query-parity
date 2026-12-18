module
public import Theory.SubstringCrux

/-!
# Simultaneous coefficient extraction by finite phase averaging

For a given profile,
each setting selects at most one enabled exponent. On the common
torus multiply each setting by the conjugate of its selected term,
or by zero if it selects none. The diagonal is constant. Each of the
remaining modes admits a sign reversing translation, so the same norm
bound holds for the sum of the selected coefficients.
-/

@[expose] public section
namespace Theory.SubstringSimultaneous

open Finset SubstringCrux
open scoped Classical ComplexConjugate

variable {E X P : Type} [Fintype E] [Fintype X] [Fintype P] {K : ℝ}

/-- Center the expansion at one selected exponent. -/
private theorem isolate {A : Finset (E → ℕ)} (c : (E → ℕ) → ℂ)
    {β : E → ℕ} (hβ : β ∈ A) {z : E → ℂ} (hz : ∀ i, ‖z i‖ = 1) :
    c β + ∑ α ∈ A.erase β, c α * (edgeTerm α z * conj (edgeTerm β z)) =
      conj (edgeTerm β z) * ∑ α ∈ A, c α * edgeTerm α z := by
  rw [mul_comm (conj _),sum_mul,← add_sum_erase _ _ hβ]
  simp only [mul_assoc,Complex.mul_conj',termUnit _ hz,one_pow,Complex.ofReal_one,mul_one]

/-- Select independently at most one coefficient per setting. This
estimate needs no common exponent set and no positive lower bound on
the number of selected coefficients. -/
theorem diagonal (A : X → Finset (E → ℕ)) (c : X → (E → ℕ) → ℂ)
    (f : X → (E → ℂ) → ℂ) (B : X → Finset (E → ℕ))
    (sub : ∀ s, B s ⊆ A s) (thin : ∀ s, (B s).card ≤ 1)
    (he : ∀ s z, (∑ α ∈ A s, c s α * edgeTerm α z) = f s z)
    (bounded : ∀ z : E → ℂ, (∀ i, ‖z i‖ = 1) → ∀ u : X → ℂ,
      (∀ s, ‖u s‖ ≤ 1) → ‖∑ s, u s * f s z‖ ≤ K) :
    ‖∑ s, ∑ β ∈ B s, c s β‖ ≤ K := by
  let J := Σ _ : X, Σ _ : E → ℕ, E → ℕ
  let modes : Finset J := univ.sigma fun s => (B s).sigma fun β => (A s).erase β
  let d (j : J) := c j.1 j.2.2
  let phase (j : J) (z : E → ℂ) := edgeTerm j.2.2 z * conj (edgeTerm j.2.1 z)
  have mult (j : J) (x y : E → ℂ) : phase j (x*y) = phase j x * phase j y := by
    simp only [phase,termMul,map_mul]
    exact mul_mul_mul_comm _ _ _ _
  refine removeModes (fun z : E → ℂ => ∀ i, ‖z i‖ = 1) ⟨1,by simp⟩
    (fun x y hx hy i => by simp [hx,hy]) phase mult modes d _ _ ?_ ?_
  · intro j hj
    have off := (mem_erase.mp (mem_sigma.mp (mem_sigma.mp hj).2).2).1
    exact termFlip off
  intro z hz
  let u (s : X) := ∑ β ∈ B s, conj (edgeTerm β z)
  have small (s : X) : ‖u s‖ ≤ 1 := by
    unfold u
    apply (norm_sum_le _ _).trans
    simp only [Complex.norm_conj,termUnit _ hz,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast thin s
  have expand : (∑ s, ∑ β ∈ B s, c s β) + (∑ j ∈ modes, d j * phase j z) =
      ∑ s, u s * f s z := by
    simp only [J,modes,Finset.sum_sigma,d,phase]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro s _
    unfold u
    rw [← sum_add_distrib,sum_mul,← he]
    exact sum_congr rfl fun β hβ => isolate _ (sub s hβ) hz
  rw [expand]
  exact bounded z hz u small

/-- Split the enabled expansions by profile. Each profile costs at most K
across all settings, including those at which the profile is absent. -/
theorem bound (A : X → Finset (E → ℕ)) (c : X → (E → ℕ) → ℂ)
    (f : X → (E → ℂ) → ℂ) (net : X → E → Bool) (key : (E → ℕ) → P)
    (inj : ∀ s, Set.InjOn key {α | α ∈ A s ∧ Enabled (net s) α})
    (he : ∀ s z, (∑ α ∈ A s, c s α * edgeTerm α z) = f s z)
    (bounded : ∀ z : E → ℂ, (∀ i, ‖z i‖ = 1) → ∀ u : X → ℂ,
      (∀ s, ‖u s‖ ≤ 1) → ‖∑ s, u s * f s z‖ ≤ K) :
    ‖∑ s, f s (bit (net s))‖ ≤ Fintype.card P * K := by
  let B (p : P) (s : X) := ((A s).filter (Enabled (net s))).filter fun α => key α = p
  have each (p : P) : ‖∑ s, ∑ α ∈ B p s, c s α‖ ≤ K := by
    apply diagonal A c f (B p) _ _ he bounded
    · intro s α hα
      exact (mem_filter.mp (mem_filter.mp hα).1).1
    · intro s
      apply card_le_one.mpr
      intro α hα β hβ
      obtain ⟨a,ea⟩ := mem_filter.mp hα
      obtain ⟨b,eb⟩ := mem_filter.mp hβ
      exact inj s (mem_filter.mp a) (mem_filter.mp b) (ea.trans eb.symm)
  have split (s : X) : f s (bit (net s)) = ∑ p, ∑ α ∈ B p s, c s α := by
    unfold B
    rw [sum_fiberwise _ key (c s),← he,sum_filter]
    apply sum_congr rfl
    intro α _
    rw [enabledValue]
    split <;> simp
  simp_rw [split]
  rw [sum_comm]
  apply (norm_sum_le _ _).trans
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    (sum_le_sum (s := univ) (fun p _ => each p))

end Theory.SubstringSimultaneous
end
