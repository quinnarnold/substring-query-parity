module
public import Theory.SubstringLinear

/-!
# Identifying long queries that accept the same single setting

Each short query retains its own coordinate. Each long query that ever
accepts takes the coordinate of its unique setting. The other long
queries are fixed to zero. Equal coordinates can be identified in the
monomial supports because the variables are Boolean.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringBlocks

open Finset SubstringCrux
open scoped Classical

variable {I X : Type}

def base (short : I → Prop) (y : I → Bool) : I → Bool :=
  fun i => if short i then y i else false

def combined (short : I → Prop) (long : X → I → Bool) (y : I → Bool) (s : X) : I → Bool :=
  fun i => if short i then y i else long s i

variable (short : I → Prop) (long : X → I → Bool)

/-- Queries outside this set make their monomials vanish. -/
private def live (i : I) : Prop := short i ∨ ∃ s, long s i = true

private def slot (i : I) : I ⊕ X :=
  if short i then .inl i
  else if h : ∃ s, long s i = true then .inr h.choose else .inl i

private def pull (z : I ⊕ X → Bool) (i : I) : Bool :=
  if live short long i then z (slot short long i) else false

private theorem pull_base (y : I → Bool) :
    pull short long (Sum.elim y (fun _ => false)) = base short y := by
  funext i
  by_cases h : short i
  · simp [pull, live, slot, base, h]
  by_cases k : ∃ s, long s i = true <;> simp [pull, live, slot, base, h, k]

private theorem pull_combined
    (rare : ∀ s t i, ¬short i → long s i = true → long t i = true → s = t)
    (y : I → Bool) (s : X) :
    pull short long (Sum.elim y (fun t => decide (t = s))) = combined short long y s := by
  funext i
  by_cases h : short i
  · simp [pull, live, slot, combined, h]
  by_cases k : ∃ t, long t i = true
  · have eq : k.choose = s ↔ long s i = true :=
      ⟨fun e => e ▸ k.choose_spec, fun e => rare _ _ _ h k.choose_spec e⟩
    simp [pull, live, slot, combined, h, k, eq]
  · have eq : long s i ≠ true := fun e => k ⟨s,e⟩
    simp [pull, live, combined, h, k, eq]

/-- Repetitions in a product on Boolean inputs have no effect. -/
private theorem collapse (f : I → I ⊕ X) (s : Finset I) (z : I ⊕ X → Bool) :
    (∏ j ∈ s.image f, bit z j) = ∏ i ∈ s, bit z (f i) := by
  by_cases off : ∃ i ∈ s, z (f i) = false
  · obtain ⟨i,hi,zero⟩ := off
    have e : bit z (f i) = 0 := by simp [bit,zero]
    rw [prod_eq_zero (mem_image_of_mem f hi) e, prod_eq_zero hi e]
  have on (i) (hi : i ∈ s) : bit z (f i) = 1 := by
    have e : z (f i) ≠ false := fun h => off ⟨i,hi,h⟩
    simp [bit,e]
  rw [prod_eq_one on]
  apply prod_eq_one
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  exact on i hi

private theorem collect (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ)
    (hdeg : ∀ s ∈ S, s.card ≤ d) :
    ∃ (T : Finset (Finset (I ⊕ X))) (b : Finset (I ⊕ X) → ℂ),
      (∀ t ∈ T, t.card ≤ d) ∧
      ∀ z : I ⊕ X → Bool, multi T b (bit z) = ↑(predict S a (pull short long z)) := by
  let keep (s : Finset I) := ∀ i ∈ s, live short long i
  let R := S.filter keep
  let f (s : Finset I) := s.image (slot short long)
  let T := R.image f
  let b (t) := ∑ s ∈ R with f s = t, (a s : ℂ)
  refine ⟨T,b,?_,fun z => ?_⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := mem_image.mp ht
    exact card_image_le.trans (hdeg s (mem_filter.mp hs).1)
  have maps : ∀ s ∈ R, f s ∈ T := fun s hs => mem_image_of_mem f hs
  let value (s : Finset I) := (a s : ℂ) * ∏ i ∈ s, bit (pull short long z) i
  have vanish (s) (hs : s ∈ S) (out : s ∉ R) : value s = 0 := by
    have no : ¬ ∀ i ∈ s, live short long i := fun h => out (mem_filter.mpr ⟨hs,h⟩)
    push Not at no
    obtain ⟨i,hi,dead⟩ := no
    have e : bit (pull short long z) i = 0 := by simp [bit,pull,dead]
    unfold value
    rw [prod_eq_zero hi e, mul_zero]
  rw [← predictCast]
  change multi T b (bit z) = ∑ s ∈ S, value s
  rw [← sum_subset (filter_subset keep S) vanish, ← sum_fiberwise_of_maps_to maps value, multi]
  refine sum_congr rfl fun t _ => ?_
  unfold b
  rw [sum_mul]
  refine sum_congr rfl fun s hs => ?_
  obtain ⟨inR,eq⟩ := mem_filter.mp hs
  rw [← eq]
  unfold f
  rw [collapse]
  unfold value
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [bit, bit, pull, ite_eq_left ((mem_filter.mp inR).2 i hi)]


/-- Identify all long queries witnessing the same setting and collect
the resulting square-free monomials. The bound holds on the whole
Boolean cube, including assignments with several active settings. -/
theorem tie [Fintype I] [Fintype X] (S : Finset (Finset I)) (a : Finset I → ℝ) (d : ℕ)
    (hdeg : ∀ s ∈ S, s.card ≤ d)
    (bounded : ∀ x : I → Bool, |predict S a x| ≤ 2)
    (short : I → Prop) (long : X → I → Bool)
    (rare : ∀ s t i, ¬short i → long s i = true → long t i = true → s = t) :
    ∃ (T : Finset (Finset (I ⊕ X))) (b : Finset (I ⊕ X) → ℂ),
      (∀ t ∈ T, t.card ≤ d) ∧
      (∀ x : I ⊕ X → ℂ, (∀ i, x i = 0 ∨ x i = 1) → ‖multi T b x‖ ≤ 2) ∧
      ∀ (y : I → Bool) (s : X), SubstringLinear.diff T b (bit y) s =
        ↑(predict S a (combined short long y s) - predict S a (base short y)) := by
  obtain ⟨T,b,deg,eval⟩ := collect short long S a d hdeg
  refine ⟨T,b,deg,?_,?_⟩
  · intro x hx
    let z (i) := decide (x i = 1)
    have eq : x = bit z := by
      funext i
      rcases hx i with e|e <;> simp [bit,z,e]
    rw [eq, eval, Complex.norm_real, Real.norm_eq_abs]
    exact bounded _
  · intro y s
    have on : Sum.elim (bit y) (SubstringLinear.unit s) =
        bit (Sum.elim y (fun t => decide (t = s))) := by
      funext i
      cases i with
      | inl i => rfl
      | inr t => simp [bit,SubstringLinear.unit]
    have off : Sum.elim (bit y) (0 : X → ℂ) =
        bit (Sum.elim y (fun _ => false)) := by
      funext i
      cases i with
      | inl i => rfl
      | inr t => simp [bit]
    rw [SubstringLinear.diff, on, off, eval, eval, pull_combined short long rare,
      pull_base, Complex.ofReal_sub]

end Theory.SubstringBlocks
end
end
