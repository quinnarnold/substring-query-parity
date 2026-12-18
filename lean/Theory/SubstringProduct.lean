module
public import Theory.SubstringCrux
public import Theory.SubstringPermanent
public import Theory.SubstringPartial
public import Theory.SubstringWalsh
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed sums over independent permutation switches

A monomial prescribes a list of entries at each switch. The Walsh minor
estimate applies even to an empty list. Multiplying the local estimates
gives a bound on signed mass, then the same short-profile argument as for
binary switches gives the degree inequality.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringProduct
open Finset SubstringCrux SubstringPartial SubstringWalsh
open scoped Classical
variable {E L : Type} {h : ℕ}

abbrev Setting (L : Type) (h : ℕ) := L → Equiv.Perm (W h)

def edge (label : E → L) (row col : E → W h) (s : Setting L h) (e : E) : Bool :=
  decide (s (label e) (row e) = col e)

def req (label : E → L) (row col : E → W h) (α : E → ℕ) (j : L)
    (x y : W h) : Prop := ∃ e, α e ≠ 0 ∧ label e = j ∧ row e = x ∧ col e = y

variable (label : E → L) (row col : E → W h)

theorem allow (α : E → ℕ) (s : Setting L h) :
    Enabled (edge label row col s) α ↔ ∀ j, accept (req label row col α j) (s j) := by
  constructor
  · rintro en _ _ _ ⟨e,he,rfl,rfl,rfl⟩
    exact decide_eq_true_iff.mp (en e he)
  intro hs e he
  exact decide_eq_true_iff.mpr (hs _ _ _ ⟨e,he,rfl,rfl,rfl⟩)

def localSign (p : Equiv.Perm (W h)) := ∏ x, H x (p x)

def cost (h : ℕ) : ℝ :=
  (Fintype.card (W h) : ℝ)^Fintype.card (W h) /
    (Nat.factorial (Fintype.card (W h)) : ℝ)

theorem one_switch (R : W h → W h → Prop) :
    (∑ p ∈ choices R, localSign p)^2 ≤ cost h * ((choices R).card : ℝ) := by
  have minor (I : Type) [Fintype I] [DecidableEq I] (u v : I ↪ W h) :
      (∑ σ : Equiv.Perm I, ∏ i, H (u i) (v (σ i)))^2 ≤
        (Fintype.card (W h) : ℝ)^Fintype.card I :=
    SubstringPermanent.bound (I:=I) (fun i j => H (u i) (v j)) (Fintype.card (W h) : ℝ)
      (Nat.cast_nonneg _) (SubstringWalsh.bound u v)
  unfold cost localSign
  rw [div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  exact SubstringPartial.bound H sq minor R


variable [Fintype L]

def sign (s : Setting L h) : ℝ := ∏ j, localSign (s j)

theorem factor (α : E → ℕ) (g : Equiv.Perm (W h) → ℝ) :
    (∑ s : Setting L h, if Enabled (edge label row col s) α then ∏ j, g (s j) else 0) =
    ∏ j, ∑ p ∈ choices (req label row col α j), g p := by
  let R := req label row col α
  simp only [choices,sum_filter]
  rw [Fintype.prod_sum (fun j p => if accept (R j) p then g p else 0)]
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Enabled (edge label row col s) α
  · rw [ite_eq_left hs]
    have ok := (allow label row col α s).mp hs
    exact prod_congr rfl fun j _ => (ite_eq_left (ok j)).symm
  · rw [ite_eq_right hs]
    rw [allow] at hs
    push Not at hs
    obtain ⟨j,no⟩ := hs
    exact (prod_eq_zero (mem_univ j) (ite_eq_right no)).symm

theorem cost_nonneg (h : ℕ) : 0 ≤ cost h := by
  unfold cost
  positivity

theorem mass : MassBound (edge label row col) sign (cost h ^ Fintype.card L) := by
  intro α
  have count := factor label row col α (fun _ => (1:ℝ))
  simp only [prod_const_one, sum_const, nsmul_eq_mul, mul_one] at count
  unfold sign
  rw [factor label row col α localSign,count,← prod_pow,
    ← card_univ (α:=L), ← prod_const, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) (fun _ _ => one_switch _)



variable {I J V : Type} [Fintype E] [Fintype I] [Fintype V]

/-- Signed-mass degree inequality. q is the switch size and L is
the index type of switches. Each query is a union of at most b
alternatives, each involving at most k paths or record intervals. -/
theorem degree (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ) (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, s.card ≤ d) (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (b : ℕ) (D : I → Finset J) (e : I → J → E → ℕ) (small : ∀ i, (D i).card ≤ b)
    (src : E → V) (dst : E → Option V) (level : V → ℕ)
    (forward : ∀ i v, dst i = some v → level (src i) < level v)
    (det : ∀ s v, ∃! i, src i = v ∧ edge label row col s i = true)
    (addr : ℕ → V) (N k : ℕ) (fees : ∀ i, ∀ j ∈ D i, Pieces src dst addr N k (e i j))
    (γ : ℝ) (hγ : 0 ≤ γ)
    (margin : ∀ s, 2*γ ≤ sign s * predict S a (answers D e (edge label row col s))) :
    let q := Fintype.card (W h)
    4 * γ^2 * ((Nat.factorial q : ℝ)^Fintype.card L)^2 ≤
      ((q:ℝ)^q)^Fintype.card L *
        ((2*(Fintype.card V + N + 2) + d*b*(k*2)).choose (d*b*(k*2)) : ℝ)
        * ((32*(2+2^b) : ℝ)^d)^2 := by
  have raw := signed_intervals S a d hd hdeg bounded b D e small (edge label row col)
    sign _ (pow_nonneg (cost_nonneg _) _) (mass label row col) src dst level forward det
    addr N k fees γ hγ margin
  let q := Fintype.card (W h)
  have size : Fintype.card (Setting L h) = (Nat.factorial q)^Fintype.card L := by
    unfold Setting
    rw [Fintype.card_fun,Fintype.card_perm]
  rw [size,Nat.cast_pow,cost,div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div] at raw
  have pos : (0 : ℝ) < (Nat.factorial q : ℝ)^Fintype.card L :=
    pow_pos (by exact_mod_cast Nat.factorial_pos _) _
  rw [le_div_iff₀ pos] at raw
  rw [mul_assoc,← pow_two] at raw
  exact raw


end Theory.SubstringProduct
end
