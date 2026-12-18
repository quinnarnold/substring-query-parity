module
public import Theory.SubstringAtlas
public import Theory.SubstringCensus
public import Theory.SubstringTwoMix
public import Theory.SubstringTwoSize
public import Theory.SubstringLeaves
public import Theory.SubstringClass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recovery probability with a fixed budget of substring queries

For 1 ≤ t ≤ n the logarithm of the optimal worst-case recovery
probability is -n + 2t log₂(n/t) + O(t) with absolute constants.
The bounds below do not require attainment of an optimal procedure.
The argument uses only finite-dimensional query operations.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringCapacity

open Finset SubstringParity SubstringQuantum SubstringUpper SubstringCosts
  SubstringCensus
open scoped Classical

variable {n t s : ℕ} {p : ℝ}

/-- Eliminate the intermediate scale s and collect all factors exponential in t. -/
private theorem combine (ht : 0 < t) (hs : t*s ≤ 2*n) :
    2 * (2:ℝ)^(23*t) * ((2^(27*t) * (s:ℝ)^(2*t)) * (2*16^t)^2)
      ≤ (2^32 * (n:ℝ)/t)^(2*t) := by
  have st : (s:ℝ) ≤ 2*n/t := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact_mod_cast hs
  calc
    _ = 2^(3+58*t) * (s:ℝ)^(2*t) := by
      rw [show (16:ℝ) = 2^4 by norm_num,←pow_mul, mul_pow, ←pow_mul,
        show 3+58*t = 1+23*t+(27*t+(2+4*t*2)) by omega]
      simp only [pow_add, pow_one]
      ring
    _ ≤ 2^(62*t) * (2*(n:ℝ)/t)^(2*t) := by
      gcongr
      · norm_num
      · omega
    _ = _ := by
      rw [show 62*t = 31*(2*t) by omega, pow_mul, ←mul_pow, ←mul_div_assoc,
          ←mul_assoc, ←pow_succ]

/-- The normalized success bound applies to every adaptive procedure,
including intermediate measurements and decoding at every leaf. -/
theorem ceiling (ht : 0 < t) (hn : t ≤ n) {Z O : Type*} [Fintype Z]
    (P : Procedure (Question n) Z O t) (v : State (Question n) Z) (hv : mass v = 1)
    (decode : O → Word n)
    (success : ∀ x, p ≤ P.prob v (oracle x) (fun z => decode z = x)) :
    p * (2:ℝ)^n ≤ (2^32 * (n:ℝ)/t)^(2*t) := by
  by_cases hp : 0 ≤ p
  swap
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hp) (by positivity)).trans
      (by positivity)
  obtain ⟨m,r,hm,hm',fit,scale⟩ := parameters ht hn
  let s := 2^r
  let L := m+2*r+2
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨low,up⟩ := length_bounds (r:=r) hm hm'
  obtain ⟨D,C,same,big⟩ := SubstringClass.large hs ht fit (by omega) low
  have cover : (2:ℝ)^n ≤ 2 * 2^(23*t) * C.card := by
    exact_mod_cast big.trans (Nat.mul_le_mul_right C.card
      (Nat.mul_le_mul_left 2 (dictionaries hs fit up)))
  obtain ⟨e,data⟩ := SubstringAtlas.atlas (L:=L) (r:=r) hm hm' rfl D
  have onClass := SubstringMass.bound P v hv decode oracle C e oracle
    (fun x hx => (data x (same x hx)).1) (2^(27*t) * s^(2*t)) (by
      intro x hx
      obtain ⟨short,ends,sizeS,sizeE,profile⟩ := (data x (same x hx)).2
      exact (SubstringSpan.count e (oracle x) t _ _ short ends sizeS sizeE profile).trans
        (profiles hs fit))
  push_cast at onClass
  have lower : (C.card:ℝ)*p ≤ ∑ x ∈ C, P.prob v (oracle x) (fun z => decode z = x) := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=C) (fun x _ => success x))
  calc
    _ ≤ p * (2 * 2^(23*t) * C.card) := mul_le_mul_of_nonneg_left cover hp
    _ = 2 * 2^(23*t) * ((C.card:ℝ)*p) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (lower.trans onClass) (by positivity)).trans
      (combine ht scale)

/-- The success probability p is encoded by the additive parameter p−1/2.
No lower bound on that parameter is imposed in the feasibility definitions. -/
theorem reconstruction (ht : 0 < t) (hn : t ≤ n) :
    t ∈ quantum (n:=n) id (((n:ℝ)/(64*t))^(2*t)/2^n - 1/2) ∧
    (∀ p : ℝ, t ∈ quantum (n:=n) id (p-1/2) →
      p * 2^n ≤ (2^32 * (n:ℝ)/t)^(2*t)) ∧
    (∀ p : ℝ, t ∈ randomized (n:=n) id (p-1/2) → p * 2^n ≤ 2^t) := by
  refine ⟨?_, ?_, fun _ h => SubstringLeaves.bound h⟩
  · let p := ((n:ℝ)/(64*t))^(2*t)/2^n
    have eq : p * 2^n = ((n:ℝ)/(64*t))^(2*t) := div_mul_cancel₀ _ (by positivity)
    rcases SubstringTwoSize.size ht eq with h|⟨b,hb,fit,h₁,h₂⟩
    · exact SubstringTwoMix.blind n t h
    · exact SubstringTwoMix.bound ht hb fit h₁ h₂
  · rintro p ⟨O,Z,_,P,v,decode,hv,ok⟩
    apply ceiling ht hn P v hv decode
    intro x
    simpa only [add_sub_cancel,add_sub_cancel_left,id] using ok x

end Theory.SubstringCapacity
end
end
