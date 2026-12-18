module
public import Theory.SubstringCapacity
public import Theory.SubstringGuess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Theorems 1–3 on substring queries

The query cost sets use success probability 1/2 + γ. Thus recovery with
success p uses parameter p − 1/2, which may be negative. Theorem 2 takes
the supremum over uniform guarantees, without assuming an optimizer.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringPaper

open SubstringParity SubstringCosts SubstringUpper SubstringBudget
open SubstringReduction (c threshold)
open scoped Classical

variable {n t : ℕ} {a γ : ℝ}

/-- The four minima and their bounds for any target that determines parity. -/
theorem theorem1 (ha : 0 < a) (rate : a < 1/2) :
    0 < c a ∧ ∀ {n : ℕ}, threshold a ≤ n → ∀ {γ : ℝ}, (2:ℝ)^(-a*n) ≤ γ → γ ≤ 1/2 →
      ∀ {O : Type} {f : Word n → O}, Reads f → Bounds f γ (c a) :=
  ⟨SubstringReduction.c_pos rate,
    fun {_} hn {_} lo hi {_} {_} reads => theorem_eight ha rate hn lo hi reads⟩

/-- The explicit sufficient threshold in the general construction is large.
The binary construction uses its own starting length. -/
theorem threshold_gt (ha : 0 < a) (rate : a < 1/2) : 2^36000 < threshold a := by
  suffices ∀ d : ℕ, d ≤ 129*284 → 2^d < threshold a from this 36000 (by decide)
  intro d hd
  let τ := 1-2*a
  let h := ⌈8/τ⌉₊
  let R := ⌈128/τ⌉₊
  let k := h+R+3
  let m := R*(2*k+2)/h+1
  have pos : 0 < τ := by unfold τ; linarith
  have hh : 8 < h := Nat.lt_ceil.mpr ((lt_div_iff₀ pos).mpr (by
    norm_num; unfold τ; linarith))
  have hr : 128 < R := Nat.lt_ceil.mpr ((lt_div_iff₀ pos).mpr (by
    norm_num; unfold τ; linarith))
  have lower : 129*284 ≤ R*(2*k+2) := Nat.mul_le_mul hr (by unfold k; omega)
  have exponent : d < h*m :=
    hd.trans_lt (lower.trans_lt (Nat.lt_mul_div_succ _ (by omega : 0 < h)))
  refine (Nat.pow_lt_pow_right (by decide : 1 < 2) exponent).trans_le ?_
  calc
    2^(h*m) = (2^h)^m := pow_mul _ _ _
    _ ≤ (2^h)^m*(R+1)*SubstringSizing.width h k m :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_mul_of_pos_right _ (by unfold SubstringSizing.width; positivity))
    _ ≤ threshold a := by
      change _ ≤ 2*((2^h)^m*(R+1)*SubstringSizing.width h k m+(2*k+2))+1
      omega

/-- At error 1/3 the binary threshold condition holds for n ≥ 4320.
For smaller positive n even degree one exceeds the required lower bound. -/
theorem constantError {O : Type} {f : Word n → O} (hn : 1 ≤ n) (reads : Reads f) :
    Bounds f (1/6) (1/10^8) := by
  by_cases h : 4320 ≤ n
  · apply theorem_one (by omega) _ (by norm_num) reads
    have big : (4320:ℝ) ≤ (n:ℝ) := by exact_mod_cast h
    calc
      (2:ℝ)^(-(n:ℝ)/1440) ≤ (2:ℝ)^(-((3:ℕ):ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      _ = 1/8 := by rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; norm_num
      _ ≤ 1/6 := by norm_num
  · apply compare (by norm_num) reads
    intro P _ valid
    have degree := SubstringParity.positive_degree hn P (by norm_num : (0:ℝ) < 1/6) valid
    have lo : (1:ℝ) ≤ P.totalDegree := by exact_mod_cast degree
    have hi : (n:ℝ) < 4320 := by exact_mod_cast (lt_of_not_ge h)
    linarith only [lo,hi]

/-- The best worst-case probability of recovery with at most t queries. -/
def pT (n t : ℕ) : ℝ := sSup {p : ℝ | t ∈ quantum (n:=n) id (p-1/2)}

private theorem log_error (ht : 0 < t) (hn : t ≤ n) {p : ℝ}
    (low : ((n:ℝ)/(64*t))^(2*t) ≤ 2^n*p)
    (high : 2^n*p ≤ (2^32*(n:ℝ)/t)^(2*t)) :
    |logTwo p - (-(n:ℝ) + 2*t*logTwo ((n:ℝ)/t))| ≤ 64*t := by
  have npos := ht.trans_le hn
  have pos : 0 < (2:ℝ)^n*p := lt_of_lt_of_le (by positivity) low
  have hp := pos_of_mul_pos_right pos (by positivity : 0 ≤ (2:ℝ)^n)
  have l := Real.log_le_log (by positivity) low
  have u := Real.log_le_log pos high
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), show (64:ℝ) = 2^6 by norm_num,
    Real.log_pow, Real.log_mul (by positivity) hp.ne', Real.log_pow] at l
  rw [Real.log_mul (by positivity) hp.ne', Real.log_pow, Real.log_pow,
    Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow] at u
  push_cast at l u
  unfold logTwo
  rw [Real.log_div (by positivity) (by positivity), ← mul_div_assoc, abs_le]
  constructor
  · rw [le_sub_iff_add_le, ← add_assoc, ← le_sub_iff_add_le, ← sub_div,
      le_div_iff₀ two]
    linarith only [l, mul_nonneg (Nat.cast_nonneg t) two.le]
  · rw [sub_le_iff_le_add, ← add_assoc, ← sub_le_iff_le_add, ← sub_div,
      div_le_iff₀ two]
    linarith only [u]

/-- The logarithmic estimate, both finite bounds, an attaining procedure
for the lower guarantee, and the randomized ceiling. -/
theorem theorem2 (ht : 1 ≤ t) (hn : t ≤ n) :
    |logTwo (pT n t) - (-(n:ℝ) + 2*t*logTwo ((n:ℝ)/t))| ≤ 64*t ∧
    ((n:ℝ)/(64*t))^(2*t) ≤ 2^n*pT n t ∧
    2^n*pT n t ≤ (2^32*(n:ℝ)/t)^(2*t) ∧
    t ∈ quantum (n:=n) id (((n:ℝ)/(64*t))^(2*t)/2^n - 1/2) ∧
    ∀ p : ℝ, t ∈ randomized (n:=n) id (p-1/2) → p ≤ (2:ℝ)^t/2^n := by
  obtain ⟨witness,ceiling,coins⟩ := SubstringCapacity.reconstruction ht hn
  let A := {p : ℝ | t ∈ quantum (n:=n) id (p-1/2)}
  have pos : 0 < (2:ℝ)^n := by positivity
  have mem : ((n:ℝ)/(64*t))^(2*t)/2^n ∈ A := witness
  have up : ∀ p ∈ A, p ≤ (2^32*(n:ℝ)/t)^(2*t)/2^n :=
    fun p hp => (le_div_iff₀ pos).mpr (ceiling p hp)
  have lo := (div_le_iff₀ pos).mp (le_csSup (show BddAbove A from ⟨_,up⟩) mem)
  have hi := (le_div_iff₀ pos).mp (csSup_le (show A.Nonempty from ⟨_,mem⟩) up)
  rw [mul_comm (sSup A)] at lo hi
  exact ⟨log_error ht hn lo hi, lo, hi, witness, fun p hp => (le_div_iff₀ pos).mpr (coins p hp)⟩

/-- Uniform random seeds, quantum procedures, and a bounded polynomial
for prediction at advantage γ and recovery at success 2γ. -/
theorem theorem3 (f : Word n → Bool) (pos : 0 < γ) (half : γ ≤ 1/2) :
    (∃ t : ℕ, (t:ℝ) ≤ 5*(1+L n γ) ∧ ∃ trees : Word n × Bool → Tree (Question n) Bool,
      (∀ z, (trees z).depth ≤ t) ∧ ∀ x, 1/2 + γ ≤
        SubstringRandom.probability trees (oracle x) (f x)) ∧
    (∃ t : ℕ, (t:ℝ) ≤ 5*(1+L n γ) ∧ ∃ trees : Word n → Search n,
      (∀ z, (trees z).depth ≤ t) ∧ ∀ x, 2*γ ≤
        ((Finset.univ.filter fun z => (trees z).run (oracle x) = x).card : ℝ) / (2:ℝ)^n) ∧
    (∃ t : ℕ, (t:ℝ) ≤ 50000000*(1+L n γ/u n γ) ∧ t ∈ quantum f γ) ∧
    (∃ t : ℕ, (t:ℝ) ≤ 50000000*(1+L n γ/u n γ) ∧ t ∈ quantum (n:=n) id (2*γ-1/2)) ∧
    (∃ P : MvPolynomial (Question n) ℝ, (P.totalDegree:ℝ) ≤ 100000000*(1+L n γ/u n γ) ∧
      (∀ y, 0 ≤ atBits P y ∧ atBits P y ≤ 1) ∧
      ∀ x, |atBits P (oracle x) - (if f x then (1:ℝ) else 0)| ≤ 1/2-γ) := by
  obtain ⟨d,cost,D,_,count,solve⟩ := SubstringRandom.randomized f pos half
  obtain ⟨t,small,p,v,norm,ok⟩ := SubstringTiny.quantum f γ pos half
  obtain ⟨s,cheap,q,w,unit,hits⟩ := SubstringGuess.quantum pos half n
  refine ⟨⟨d,cost,D,count,solve⟩, SubstringGuess.randomized pos half n,
    ⟨t,small,Bool,_,inferInstance,p,v,id,norm,ok⟩,
    ⟨s,cheap,Word n,_,inferInstance,q,w,id,unit,?_⟩, SubstringTiny.polynomial f γ pos half⟩
  simpa using hits

end Theory.SubstringPaper
end
end
