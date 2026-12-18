module
public import Theory.SubstringUpper
public import Theory.SubstringPrefix
public import Theory.SubstringBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Randomized substring queries at small advantage

A uniform seed fixes an entire deterministic query tree. Use the
first n-j bits of a uniform candidate as the initial query. On a
positive answer extend that occurrence to reconstruct the word.
On a negative answer return an independent fair bit. The depth
bound holds on all answer arrays, including inconsistent ones.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringRandom

open Finset Theory.SubstringParity Theory.SubstringUpper Theory.SubstringPrefix
open scoped Classical

variable {n j t : ℕ} {γ : ℝ} {Ω : Type*} [Fintype Ω]

/-- Fraction of the seeds giving the specified bit on an answer array. -/
def probability (trees : Ω → Tree (Question n) Bool) (y : Question n → Bool) (bit : Bool) : ℝ :=
  ((univ.filter fun s => (trees s).run y = bit).card : ℝ) / Fintype.card Ω

/-- A uniform distribution over deterministic trees has worst-case
query budget t and pointwise advantage at least γ for f. -/
def Solves (trees : Ω → Tree (Question n) Bool) (f : Word n → Bool) (t : ℕ) (γ : ℝ) : Prop :=
  Nonempty Ω ∧ (∀ s, (trees s).depth ≤ t) ∧
  ∀ x, 1/2 + γ ≤ probability trees (oracle x) (f x)

/-! ## A deterministic query tree for each seed -/

/-- Replace each output word by its prescribed bit. -/
def decideLeaf (f : Word n → Bool) : Search n → Tree (Question n) Bool
  | .leaf x => .leaf (f x)
  | .branch q yes no => .branch q (decideLeaf f yes) (decideLeaf f no)

theorem decideLeaf_run (f : Word n → Bool) (d : Search n) (y : Question n → Bool) :
    (decideLeaf f d).run y = f (d.run y) := by
  induction d with
  | leaf x => rfl
  | branch q yes no hy hn => simp only [decideLeaf,Tree.run,hy,hn,apply_ite f]

theorem decideLeaf_depth (f : Word n → Bool) (d : Search n) :
    (decideLeaf f d).depth = d.depth := by
  induction d with
  | leaf x => rfl
  | branch q yes no hy hn => simp only [decideLeaf,Tree.depth,hy,hn]

/-- A uniform candidate and an independent fair fallback bit.
The unused suffix makes every length-(n-j) guess equally frequent. -/
abbrev Seed (n : ℕ) := Word n × Bool

def guess (z : Word n) (j : ℕ) : Word (n-j) := fun k => z ⟨k.val,by omega⟩

def trial (f : Word n → Bool) (hj : j ≤ n) (s : Seed n) : Tree (Question n) Bool :=
  .branch («prefix» s.1 (n-j))
    (decideLeaf f (growRight j (n-j) (guess s.1 j) (Nat.sub_add_cancel hj)))
    (.leaf s.2)

/-- If the guess occurs anywhere, reconstruction from it succeeds.
The first answer gives no location information. -/
theorem trial_run (f : Word n → Bool) (hj : j ≤ n) (s : Seed n) (x : Word n) :
    (trial f hj s).run (oracle x) =
      if oracle x («prefix» s.1 (n-j)) then f x else s.2 := by
  rw [trial,Tree.run,Tree.run,decideLeaf_run]
  split
  · rename_i yes
    have hit : Occurs x (guess s.1 j) := (oracle_prefix_iff (Nat.sub_le n j)).mp yes
    rw [growRight_correct hit]
  rfl

theorem trial_depth (f : Word n → Bool) (hj : j ≤ n) (s : Seed n) :
    (trial f hj s).depth ≤ 2*j+2 := by
  rw [trial,Tree.depth,decideLeaf_depth,Tree.depth]
  have h := growRight_depth (guess s.1 j) (Nat.sub_add_cancel hj)
  omega

/-! ## Exact success probability and query budget -/

/-- Every candidate has one successful fallback bit, and it has two
successful bits exactly when its queried prefix occurs. -/
theorem count (f : Word n → Bool) (hj : j ≤ n) (x : Word n) :
    (univ.filter fun s => (trial f hj s).run (oracle x) = f x).card =
      2^n + (univ.filter fun z => oracle x («prefix» z (n-j)) = true).card := by
  have pair (z : Word n) :
      (∑ c : Bool, if (trial f hj (z,c)).run (oracle x) = f x then (1:ℕ) else 0) =
        1 + (if oracle x («prefix» z (n-j)) then 1 else 0) := by
    rw [Fintype.sum_bool,trial_run,trial_run]
    cases oracle x («prefix» z (n-j)) <;> cases f x <;> simp
  rw [card_filter,Fintype.sum_prod_type]
  simp_rw [pair]
  rw [sum_add_distrib,← card_filter]
  simp [Word]


theorem trial_probability (f : Word n → Bool) (hj : j ≤ n) (x : Word n) :
    probability (trial f hj) (oracle x) (f x) =
      1/2 + ((univ.filter fun z => oracle x («prefix» z (n-j)) = true).card : ℝ) /
        (2*(2:ℝ)^n) := by
  rw [probability,count]
  simp only [Seed,Word,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

/-- Every guess sharing the first n-j bits succeeds. Further matches
can increase the advantage. This includes j = 0 and j = n. -/
theorem trial_solves (f : Word n → Bool) (hj : j ≤ n) :
    Solves (trial f hj) f (2*j+2) (1 / (2*(2:ℝ)^(n-j))) := by
  refine ⟨inferInstance,trial_depth f hj,fun x => ?_⟩
  rw [trial_probability]
  apply add_le_add le_rfl
  calc
    _ = (2:ℝ)^j / (2*2^n) := by
      apply (div_eq_div_iff (by positivity) (by positivity)).mpr
      rw [one_mul,← mul_assoc,mul_comm ((2:ℝ)^j) 2,mul_assoc,← pow_add,Nat.add_sub_of_le hj]
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast guess_count x hj

/-- Randomized upper bound. For every predicate on
words of any length, the same uniform choice of n+1 random bits works
for all hidden inputs. Only the decision tree depends on the predicate
and the target advantage. -/
theorem randomized (f : Word n → Bool) (hγ : 0 < γ) (half : γ ≤ 1/2) :
    ∃ t : ℕ, (t:ℝ) ≤ 5*(1 + SubstringBudget.L n γ) ∧
      ∃ trees : Seed n → Tree (Question n) Bool, Solves trees f t γ := by
  obtain ⟨j,hj,amp,cost⟩ := SubstringBudget.randomized (n:=n) hγ half
  obtain ⟨seed,budget,success⟩ := trial_solves f hj
  refine ⟨2*j+2,?_,trial f hj,seed,budget,fun x => ?_⟩
  · push_cast
    linarith
  have le : γ ≤ 1 / (2*(2:ℝ)^(n-j)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rwa [← mul_assoc]
  exact (add_le_add le_rfl le).trans (success x)

end Theory.SubstringRandom
end
end
