module
public import Theory.SubstringLinear
public import Theory.SubstringSimultaneous
import Mathlib.Tactic.Ring

/-!
# The diagonal estimate for signed settings

Substitute the short
queries in the left block, fixing the right block through each of
the two evaluations defining a unit difference. All resulting
exponents use at most d b alternatives. The profiles are multisets
of signed endpoints. Their number multiplies the common bound from
linear extraction, with no dependence on the number of settings.
-/

@[expose] public section
namespace Theory.SubstringDiagonal

open Finset SubstringCrux SubstringLinear
open scoped Classical

variable {I J E V X : Type} [Fintype E]

/-- A fixed right block contributes constants and therefore requires
no extra edge exponents. This also applies when b is zero. -/
private theorem fixed (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (d : ℕ) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (v : X → ℂ) :
    Collected D e (d*b) (fun z => multi S a (Sum.elim (fun i => query (D i) (e i) z) v)) := by
  let g (j : I ⊕ X) (z : E → ℂ) := Sum.elim (fun i => query (D i) (e i) z) v j
  have atom (j : I ⊕ X) : Collected D e b (g j) := by
    rcases j with i | s
    · change Collected D e b (query (D i) (e i))
      refine Collected.oneSub (Collected.enlarge (Collected.prodOf (D i)
        (fun j z => 1-edgeTerm (e i j) z) (n := 1)
        (fun _ h => Collected.oneSub (Collected.single h))) ?_)
      simpa using small i
    · exact Collected.constant (v s)
  refine Collected.sumOf S (fun T z => a T * ∏ j ∈ T, g j z) ?_
  intro T hT
  refine Collected.enlarge (Collected.mul (Collected.constant (n := 0) (a T))
    (Collected.prodOf T g (fun j _ => atom j))) ?_
  rw [zero_add]
  exact Nat.mul_le_mul_right _ (hdeg _ hT)

theorem collected (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (d : ℕ) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (s : X) :
    Collected D e (d*b) (fun z => diff S a (fun i => query (D i) (e i) z) s) := by
  simp only [diff,sub_eq_add_neg]
  refine Collected.add (fixed S a d hdeg b D e small (unit s)) ?_
  obtain ⟨A,c,desc,expansion⟩ := fixed S a d hdeg b D e small 0
  exact ⟨A,fun α => -c α,desc,fun z => by simp only [neg_mul,sum_neg_distrib,expansion]⟩

/-- A linear combination of the differences is bounded on the common
torus. Evaluating each difference at its own enabled network costs
one such bound for each possible endpoint profile. -/
theorem estimate [Fintype V] [Fintype X] [Fintype I]
    (S : Finset (Finset (I ⊕ X))) (a : Finset (I ⊕ X) → ℂ)
    (d : ℕ) (hd : 1 ≤ d) (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I ⊕ X → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi S a x‖ ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (net : X → E → Bool) (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ net s i = true)
    (addr : ℕ → V) (N k : ℕ) (fees : ∀ i, ∀ j ∈ D i, Pieces src dst addr N k (e i j)) :
    ‖∑ s, diff S a (bit (answers D e (net s))) s‖ ≤
      ((2*(Fintype.card V + N + 2) + d*b*(k*2)).choose (d*b*(k*2)) : ℝ) *
        (32*(2+2^b) : ℝ)^d := by
  let f (s : X) (z : E → ℂ) := diff S a (fun i => query (D i) (e i) z) s
  have expansions (s : X) : ∃ (A : Finset (E → ℕ)) (c : (E → ℕ) → ℂ),
      (∀ α ∈ A, Described D e (d*b) α) ∧
      ∀ z, (∑ α ∈ A, c α * edgeTerm α z) = f s z :=
    collected S a d hdeg b D e small s
  choose A c desc he using expansions
  let T := Bool × (Option V ⊕ Fin (N+1))
  let P := Sym (Option T) (d*b*(k*2))
  have cost (i) (j) (hj : j ∈ D i) :
      ShortBalance src dst (signedBoundary addr N) (k*2) (e i j) :=
    piecesBalance (fees i j hj)
  have prof (α) : ∃ p : P, Described D e (d*b) α →
      ShortBalance.decode (signedBoundary addr N) p = balance src dst α := by
    by_cases h : Described D e (d*b) α
    · obtain ⟨p,hp⟩ := (ShortBalance.ofDescribed cost h).profile
      exact ⟨p,fun _ => hp⟩
    · exact ⟨Sym.replicate _ none,fun ha => (h ha).elim⟩
  choose key hp using prof
  have inj (s) : Set.InjOn key {α | α ∈ A s ∧ Enabled (net s) α} := by
    intro α hα β hβ eq
    apply balanceUnique src dst level forward _ (det s) hα.2 hβ.2
    rw [← hp α (desc s α hα.1),← hp β (desc s β hβ.1),eq]
  have card : Fintype.card T = 2*(Fintype.card V + N + 2) := by
    unfold T
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_option,
      Fintype.card_fin]
    ring
  have size : Fintype.card P = (2*(Fintype.card V + N + 2) + d*b*(k*2)).choose (d*b*(k*2)) := by
    rw [show Fintype.card P = _ from Sym.card_sym_eq_choose _,Fintype.card_option,
      Nat.succ_add_sub_one,card]
  have eq (s) : f s (bit (net s)) = diff S a (bit (answers D e (net s))) s := by
    have q : (fun i => query (D i) (e i) (bit (net s))) = bit (answers D e (net s)) :=
      funext (queryBoolean D e (net s))
    unfold f
    rw [q]
  rw [← size]
  simp_rw [← eq]
  apply SubstringSimultaneous.bound A c f net key inj he
  intro z hz u hu
  exact SubstringLinear.linear S a d hd hdeg bounded b
    (fun i => query (D i) (e i) z) (fun i => queryBound _ _ (small i) z hz) u hu

end Theory.SubstringDiagonal
end
