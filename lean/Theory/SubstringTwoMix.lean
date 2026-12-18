module
public import Theory.SubstringTwoRun
public import Theory.SubstringTwoLabels
public import Theory.SubstringRare
public import Theory.SubstringCosts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Recovery from two-ended interval queries on every input

The interval procedure succeeds on words whose central substring
has a unique occurrence. A uniform guess covers words with a repeated
central substring. An equal mixture gives one recovery procedure
with the stated success probability on every word.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringTwoMix

open Finset SubstringParity SubstringQuantum SubstringTwoBlock SubstringTwoLabels
  SubstringTwoRun
open scoped Classical

variable {n t b : ℕ} {p : ℝ}

/-- Guess a member of a finite family without a query. Constant output
labels work on any normalized starting state, so the same workspace
and state can be used on both sides of a mixture. -/
private theorem guess {W : Type} [Fintype W] (t : ℕ) (v : State (Question n) W)
    (hv : mass v = 1) (S : Finset (X n)) (hp : p * (S.card : ℝ) ≤ 1) :
    ∃ q : Procedure (Question n) W (X n) t,
      ∀ x ∈ S, p ≤ q.prob v (oracle x) (· = x) := by
  by_cases hs : S.Nonempty
  · let _ : Nonempty S := nonempty_coe_sort.mpr hs
    let output (z : S) : Procedure (Question n) W (X n) t := .halt (fun _ => z.val)
    obtain ⟨q,hq⟩ := SubstringRare.uniform output
    refine ⟨q,fun x hx => ?_⟩
    have pos : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    rw [hq,Fintype.card_coe,le_div_iff₀ pos]
    calc
      _ ≤ 1 := hp
      _ = (output ⟨x,hx⟩).prob v (oracle x) (· = x) := by
        simpa [output,Procedure.prob,mass] using hv.symm
      _ ≤ _ := single_le_sum (fun z _ => (output z).prob_nonneg _ _ _) (mem_univ _)
  exact ⟨.halt (fun _ => fun _ => false), fun x hx => (hs ⟨x,hx⟩).elim⟩

/-- A uniform guess from the full cube uses no queries. -/
theorem blind (n t : ℕ) {p : ℝ} (hp : p*(2:ℝ)^n ≤ 1) :
    t ∈ SubstringCosts.quantum (n := n) id (p-1/2) := by
  let v := ket (SubstringUpper.initial n)
  have hv : mass v = 1 := mass_ket _
  have cap : p * ((univ : Finset (X n)).card : ℝ) ≤ 1 := by
    simpa [X] using hp
  obtain ⟨q,hq⟩ := guess t v hv univ cap
  refine ⟨X n,Unit,inferInstance,q,v,id,hv,fun x => ?_⟩
  rw [add_sub_cancel]
  exact hq x (mem_univ _)

/-- The first inequality budgets the success of the interval queries.
The second pays for a uniform guess over all exceptional inputs. -/
theorem bound (ht : 0 < t) (hb : 0 < b) (fit : 2*(t*b) < n)
    (h1 : 2*p*(2:ℝ)^n ≤ ((b:ℝ)/2)^(2*t))
    (h2 : 2*p*(n:ℝ)*(2:ℝ)^(2*(t*b)) ≤ 1) :
    t ∈ SubstringCosts.quantum (n := n) id (p-1/2) := by
  rcases le_total p 0 with hp | hp
  · exact blind n t ((mul_nonpos_of_nonpos_of_nonneg hp (by positivity)).trans zero_le_one)
  obtain ⟨label,hlab,ok⟩ := labels fit (l fit) (r fit) (l_lt fit) (le_r fit)
  obtain ⟨q,v,hv,hq⟩ := recover hb ht fit label hlab
  have rate : 2*p ≤ ((b:ℝ)/2)^(2*t) / (2:ℝ)^n := (le_div_iff₀ (by positivity)).mpr h1
  let S := univ.filter (Exceptional (n := n) (t*b))
  have size : (S.card : ℝ) ≤ (n:ℝ)*(2:ℝ)^(2*(t*b)) := by
    have h := exceptional_card fit
    rw [show n-(n-2*(t*b)) = 2*(t*b) by omega] at h
    exact_mod_cast h
  rw [mul_assoc (2*p)] at h2
  have cap := (mul_le_mul_of_nonneg_left size (show 0 ≤ 2*p by positivity)).trans h2
  obtain ⟨g,hg⟩ := guess t v hv S cap
  obtain ⟨s,w,hw,hs⟩ := SubstringTransfer.mix q g v v hv hv
  refine ⟨X n,J n b ⊕ X n,inferInstance,s,w,id,hw,fun x => ?_⟩
  rw [add_sub_cancel,hs]
  change p ≤ (q.prob v (oracle x) (· = x) + g.prob v (oracle x) (· = x)) / 2
  by_cases hx : Exceptional (t*b) x
  · have hit := hg x (mem_filter.mpr ⟨mem_univ _,hx⟩)
    linarith only [hit,q.prob_nonneg v (oracle x) (· = x)]
  · have hit := rate.trans (hq (oracle x) x (ok x hx))
    linarith only [hit,g.prob_nonneg v (oracle x) (· = x)]

end Theory.SubstringTwoMix
end
end
