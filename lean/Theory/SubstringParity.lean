module
public import Theory.SubstringWord
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bounded approximate degree of the parity of a hidden word

A question is an arbitrary bit string of length at most n. The oracle
returns a bit testing existence of a contiguous occurrence anywhere.
The main theorem uses a real multivariate polynomial in the answer
bits with total degree in the usual sense. Approximation holds on the
promise, and the range restriction holds on the whole Boolean cube.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringParity

open SubstringCrux SubstringPhase SubstringRoutes SubstringWord
open Finset MvPolynomial
open scoped Classical

variable {n : ℕ} {I : Type*}

abbrev Question (n : ℕ) := Σ l : Fin (n+1), Fin l.val → Bool

/-- Value of every allowed unanchored question, including the empty word. -/
def oracle (x : Fin n → Bool) (q : Question n) : Bool :=
  decide (∃ i : ℕ, ∃ h : i + q.1.val ≤ n,
    ∀ j : Fin q.1.val, x ⟨i+j.val,by omega⟩ = q.2 j)

/-- The odd-weight bit as a real number. The sum is in ZMod 2. -/
def odd (x : Fin n → Bool) : ℝ :=
  if (∑ i, toBit (x i)) = 0 then 0 else 1

/-- Boolean evaluation of a real polynomial, with false = 0 and true = 1. -/
def atBits (p : MvPolynomial I ℝ) (y : I → Bool) : ℝ :=
  MvPolynomial.eval (fun i => if y i then (1:ℝ) else 0) p

theorem oracle_truncate (x : ℕ → Bool) (q : Question n) :
    oracle (fun i : Fin n => x i.val) q = decide (Occurs x n q.2) := by
  simp only [oracle, decide_eq_decide]
  constructor
  · rintro ⟨i,h,s⟩
    exact ⟨i,h,s⟩
  · rintro ⟨i,h,s⟩
    exact ⟨i,h,s⟩

/-- Group monomials by support after evaluating on Boolean points. -/
theorem multilinearize (p : MvPolynomial I ℝ) :
    ∃ (S : Finset (Finset I)) (a : Finset I → ℝ),
         (∀ s ∈ S, s.card ≤ p.totalDegree) ∧ ∀ y, predict S a y = atBits p y := by
  classical
  let g := fun t : I →₀ ℕ => t.support
  refine ⟨p.support.image g, fun s => ∑ t ∈ p.support with g t = s, p.coeff t, ?_, ?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    refine le_trans ?_ (MvPolynomial.le_totalDegree ht)
    change t.support.card ≤ ∑ i ∈ t.support, t i
    simpa using (sum_le_sum (s := t.support) (f := fun _ => 1) (g := fun i => t i)
      (fun i hi => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))
  · intro y
    unfold predict atBits
    rw [MvPolynomial.eval_eq]
    have hm : ∀ t ∈ p.support, g t ∈ p.support.image g := fun _ ht => mem_image_of_mem g ht
    rw [← sum_fiberwise_of_maps_to hm
      (fun t => p.coeff t * ∏ i ∈ t.support, (if y i then (1:ℝ) else 0)^t i)]
    refine sum_congr rfl ?_
    intro s _
    rw [sum_mul]
    refine sum_congr rfl ?_
    intro t ht
    rw [← (mem_filter.mp ht).2]
    congr 1
    refine prod_congr rfl ?_
    intro i hi
    have hn : t i ≠ 0 := Finsupp.mem_support_iff.mp hi
    split <;> simp [hn]

theorem toSigned (p : MvPolynomial I ℝ) :
    ∃ (S : Finset (Finset I)) (a : Finset I → ℝ),
      (∀ s ∈ S, s.card ≤ p.totalDegree) ∧
      ∀ y, predict S a y = 1 - 2 * atBits p y := by
  let q : MvPolynomial I ℝ := 1 + C (-2 : ℝ) * p
  obtain ⟨S,a,degree,rep⟩ := multilinearize q
  have h : q.totalDegree ≤ p.totalDegree := by
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add])
  refine ⟨S,a,fun s hs => (degree s hs).trans h, ?_⟩
  intro y
  rw [rep]
  simp only [atBits, q, map_add, map_mul, map_one, eval_C]
  ring

theorem positive_degree (hn : 1 ≤ n) (p : MvPolynomial (Question n) ℝ)
    {γ : ℝ} (hγ : 0 < γ)
    (ok : ∀ x, |atBits p (oracle x) - odd x| ≤ 1/2-γ) :
    1 ≤ p.totalDegree := by
  by_contra! hz
  have h := totalDegree_eq_zero_iff_eq_C.mp (show p.totalDegree = 0 by omega)
  let i : Fin n := ⟨0,hn⟩
  have h0 := (abs_le.mp (ok (fun _ => false))).2
  have h1 := (abs_le.mp (ok (fun j => decide (j = i)))).1
  have odd1 : odd (fun j => decide (j = i)) = 1 := by
    simp [odd,toBit]
  rw [odd1] at h1
  have ev (y : Question n → Bool) : atBits p y = p.coeff 0 := by
    unfold atBits
    conv => lhs; rw [h]
    rw [eval_C]
  rw [ev] at h0 h1
  simp [odd,toBit] at h0
  linarith

/-- Uniform unanchored-query lemma for the actual binary encoding. Every
allowed question, including the empty question, admits at most 1815 terms.
Each consists of at most two paths and one interval of complete paths.
The choice of all terms precedes the quantifier over switch settings. -/
theorem unanchored {k : ℕ} (A : Order k) (fit : 15*(4*(k+1)+2)*2^(k+1) ≤ n) :
    ∃ D : Question n → Finset (Edge k → ℕ),
      (∀ q, (D q).card ≤ 1815) ∧
      (∀ q, ∀ α ∈ D q, SubstringRecords.RecordTerm src dst (addr A) (3*2^(k+1)) α) ∧
      ∀ (s : Switch k → Bool) (q : Question n),
        oracle (fun i : Fin n => encoded code (stream (n/5) A s) i.val) q = true ↔
          ∃ α ∈ D q, Enabled (network label value s) α := by
  have tags := SubstringRecords.taggedCover (width_bound fit) (copies A) (covered A) (flag_eq A)
  obtain ⟨D,count,good,rep⟩ := familyCover code_injective code_zero alphabet
    (stream (n/5) A) (n%5) (by omega) (network label value)
    (SubstringRecords.RecordTerm src dst (addr A) (3*2^(k+1)))
    SubstringRecords.RecordTerm.empty tags (fun q : Question n => q.1.val) (fun q => q.2)
  refine ⟨D,count,good,fun s q => ?_⟩
  have eq := congrFun (rep s) q
  rw [Nat.div_add_mod] at eq
  rw [oracle_truncate,←eq]
  exact decide_eq_true_iff

/-- Main result. The lower bound on the advantage, at positive γ,
is equivalent to γ ≥ 2^(-n/1440) and uses integer powers here.
No assumption about an encoding, a routing or a signed predictor
is required in the statement. -/
theorem degree (hn : 1680 ≤ n) (γ : ℝ) (hγ : 0 < γ) (_half : γ ≤ 1/2)
    (adv : 1 ≤ γ^1440 * (2:ℝ)^n)
    (p : MvPolynomial (Question n) ℝ)
    (global : ∀ y, -(1/2-γ) ≤ atBits p y ∧ atBits p y ≤ 1 + (1/2-γ))
    (approx : ∀ x, |atBits p (oracle x) - odd x| ≤ 1/2-γ) :
    n < 10^8 * p.totalDegree := by
  classical
  obtain ⟨k,hk,fit,next⟩ := stage_choice n hn
  let A := enumeration k
  obtain ⟨D,count,terms,answer⟩ := unanchored A fit
  obtain ⟨S,a,hdeg,rep⟩ := toSigned p
  have d := positive_degree (by omega : 1 ≤ n) p hγ approx
  have bounded (y) : |predict S a y| ≤ 2 := by
    rw [rep, abs_le]
    obtain ⟨lo,hi⟩ := global y
    constructor <;> linarith
  have margin (s : Switch k → Bool) :
      2*γ ≤ parity s * predict S a (answers D (fun _ α => α) (network label value s)) := by
    let x := fun i : Fin n => encoded code (stream (n/5) A s) i.val
    have equal : answers D (fun _ α => α) (network label value s) = oracle x := by
      funext q
      exact Bool.eq_iff_iff.mpr (decide_eq_true_iff.trans (answer s q).symm)
    rw [equal,rep, ← word_sign_fin A s (by omega : 1 ≤ k) fit]
    change 2*γ ≤ SubstringRoutes.sign (∑ i, toBit (x i)) * (1-2*atBits p (oracle x))
    have err := abs_le.mp (approx x)
    by_cases h : (∑ i, toBit (x i)) = 0
    · simp only [SubstringRoutes.sign,odd, ite_eq_left h] at err ⊢
      linarith
    · simp only [SubstringRoutes.sign,odd, ite_eq_right h] at err ⊢
      linarith
  exact (SubstringRate.explicitPathIntervalBound (k+1) n hn next switches vertices
    S a _ d hdeg bounded D (fun _ α => α) count label value src dst level forward det
    (addr A) (fun q α hα => (terms q α hα).pieces) γ hγ.le adv margin).2

end Theory.SubstringParity
