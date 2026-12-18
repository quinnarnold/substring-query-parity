module
public import Theory.SubstringTiny
public import Theory.SubstringRandom
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reconstructing the hidden word with small success probability

For the randomized bound, guess a long prefix and extend any hit.
For the quantum bound, start the prefix procedure in the phase
branch alone and measure the candidate without interference.
An independent uniform guess covers the exceptional words.
Both guarantees concern the probability of recovering the entire
word on each input, before any verification query.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringGuess

open Finset SubstringQuantum SubstringParity SubstringPrefix SubstringUpper
  SubstringBlock SubstringBudget SubstringTransfer SubstringTiny
open scoped Classical

variable {n j a b t : ℕ} {γ : ℝ}

/-- Return the starting guess on failure. Any fixed fallback would suffice. -/
def extend (hj : j ≤ n) (z : Word n) : Search n :=
  .branch («prefix» z (n-j))
    (growRight j (n-j) (SubstringRandom.guess z j) (Nat.sub_add_cancel hj)) (.leaf z)

/-- Uniformly choosing a seed z yields the required success for all inputs. -/
theorem randomized (hγ : 0 < γ) (half : γ ≤ 1/2) (n : ℕ) :
    ∃ t : ℕ, (t:ℝ) ≤ 5*(1 + L n γ) ∧ ∃ trees : Word n → Search n,
      (∀ z, (trees z).depth ≤ t) ∧ ∀ x, 2*γ ≤
        ((univ.filter fun z => (trees z).run (oracle x) = x).card : ℝ) / (2:ℝ)^n := by
  obtain ⟨j,hj,amp,cost⟩ := SubstringBudget.randomized (n:=n) hγ half
  refine ⟨2*j+2, ?_, extend hj, fun z => ?_, fun x => ?_⟩
  · push_cast
    linarith
  · rw [extend, Tree.depth, Tree.depth]
    have d := growRight_depth (SubstringRandom.guess z j) (Nat.sub_add_cancel hj)
    omega
  apply (le_div_iff₀ (by positivity)).mpr
  have counts : 2^j ≤ (univ.filter fun z => (extend hj z).run (oracle x) = x).card := by
    apply (guess_count x hj).trans
    apply card_le_card
    intro z hz
    obtain ⟨_,yes⟩ := mem_filter.mp hz
    have hit : Occurs x (SubstringRandom.guess z j) :=
      (oracle_prefix_iff (Nat.sub_le n j)).mp yes
    exact mem_filter.mpr ⟨mem_univ _, by rw [extend, Tree.run, ite_eq_left yes, growRight_correct hit]⟩
  calc
    _ = γ*2*(2:ℝ)^(n-j)*2^j := by rw [mul_assoc (γ*2), ← pow_add, Nat.sub_add_cancel hj, mul_comm γ]
    _ ≤ (2:ℝ)^j := (mul_le_mul_of_nonneg_right amp (by positivity)).trans (one_mul _).le
    _ ≤ _ := by exact_mod_cast counts

private def start (n : ℕ) : Register (Question n) (Workspace n) :=
  («prefix» (fun _ : Fin n => false) 0, false, .inl (false, fun _ => false))

private def embed (h : b ≤ n) : J n b ↪ Workspace n :=
  ((Function.Embedding.refl (Word n)).sumMap
    ((Fin.castLEEmb h).prodMap (.refl _))).trans .inr

/-- Guessing an exceptional word needs no queries. Use a common workspace
so that this procedure can be mixed with the prefix procedure. -/
private theorem exceptional (ha : a ≤ n) (hγ : 0 < γ)
    (budget : 4*γ*(n:ℝ)*(2:ℝ)^(n-a) ≤ 1) (t : ℕ) :
    ∃ p : Procedure (Question n) (Workspace n) (Word n) t,
      ∀ x, Exceptional a x → 4*γ ≤ p.prob (ket (start n)) (oracle x) (· = x) := by
  let S := univ.filter (Exceptional (n := n) a)
  have mem (x : Word n) (hx : Exceptional a x) : x ∈ S := mem_filter.mpr ⟨mem_univ _,hx⟩
  by_cases h : S.Nonempty
  · let _ : Nonempty S := nonempty_coe_sort.mpr h
    let output (z : S) : Procedure (Question n) (Workspace n) (Word n) t :=
      .halt (fun _ => z.val)
    obtain ⟨p, hp⟩ := SubstringRare.uniform output
    refine ⟨p, fun x hx => ?_⟩
    rw [hp]
    have hc : (0:ℝ) < Fintype.card S := Nat.cast_pos.mpr Fintype.card_pos
    apply (le_div_iff₀ hc).mpr
    have size : (Fintype.card S:ℝ) ≤ n * (2:ℝ)^(n-a) := by
      rw [Fintype.card_coe]
      exact_mod_cast exceptional_card ha
    calc
      _ ≤ 1 := by linarith only [budget, mul_le_mul_of_nonneg_left size hγ.le]
      _ = (output ⟨x,mem x hx⟩).prob (ket (start n)) (oracle x) (· = x) := by
        simp [output, Procedure.prob_halt_ket]
      _ ≤ _ := single_le_sum (fun z _ => (output z).prob_nonneg _ _ _) (mem_univ _)
  · exact ⟨.halt (fun _ => fun _ => false), fun x hx => (h ⟨x,mem x hx⟩).elim⟩

/-- A nonexceptional word gains a factor b in probability in every block. -/
private theorem ordinary (ht : 0 < t) (hb : 0 < b) (fit : a+t*b = n)
    (gain : 4*γ*(2:ℝ)^n ≤ (Real.sqrt b)^t) :
    ∃ p : Procedure (Question n) (Workspace n) (Word n) t, ∃ v, mass v = 1 ∧
      ∀ x, ¬ Exceptional a x → 4*γ ≤ p.prob v (oracle x) (· = x) := by
  have hbn : b ≤ n := (Nat.le_mul_of_pos_left b ht).trans (by omega)
  have mono : 1 ≤ (Real.sqrt b)^t := one_le_pow₀
    (Real.one_le_sqrt.mpr (by exact_mod_cast hb))
  have rate : 4*γ ≤ ((Real.sqrt b)^t)^2 / (2:ℝ)^n := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [sq]
    exact gain.trans (le_mul_of_one_le_right (by positivity) mono)
  have prog := compileCandidate (X := X n) .inl (embed hbn)
    (true, fun _ => false) (SubstringBoost.blocks hb t fit.le)
    (SubstringBoost.single n) (SubstringBoost.single_weight n) Prod.snd
  rw [SubstringBoost.blocks_length] at prog
  obtain ⟨p, v, hv, hp⟩ := prog
  refine ⟨p, v, hv, fun x hx => ?_⟩
  have lower := hp (oracle x) (true,x)
  rw [SubstringBoost.single_hit hb fit.le hx] at lower
  exact rate.trans lower

/-- Measure a candidate after the phase operations. For the complementary
class of inputs a zero-query guess over a small set suffices. The same
mixture of the two procedures works for all hidden words. -/
theorem quantum (hγ : 0 < γ) (half : γ ≤ 1/2) (n : ℕ) :
    ∃ t : ℕ, (t:ℝ) ≤ 50000000 * (1 + L n γ / u n γ) ∧
      ∃ p : Procedure (Question n) (Workspace n) (Word n) t, ∃ v, mass v = 1 ∧
        ∀ x, 2*γ ≤ p.prob v (oracle x) (· = x) := by
  rcases SubstringBudget.quantum (n := n) hγ half with small |
    ⟨t, b, a, ht, hb, fit, gain, rare, cost⟩
  · refine ⟨2*n, by simpa using small, (reconstruct n).compile (start n) (reconstruct_depth n),
      ket (start n), mass_ket _, fun x => ?_⟩
    rw [Tree.prob_compile, reconstruct_correct, ite_eq_left rfl]
    linarith
  obtain ⟨p, v, hv, hp⟩ := ordinary ht hb fit gain
  obtain ⟨q, hq⟩ := exceptional (by omega : a ≤ n) hγ rare t
  obtain ⟨r, w, hw, hr⟩ := mix p q v (ket (start n)) hv (mass_ket _)
  refine ⟨t, cost, r, w, hw, fun x => ?_⟩
  rw [hr]
  by_cases hx : Exceptional a x
  · linarith only [hq x hx, p.prob_nonneg v (oracle x) (· = x)]
  · linarith only [hp x hx, q.prob_nonneg (ket (start n)) (oracle x) (· = x)]

end Theory.SubstringGuess
end
end
