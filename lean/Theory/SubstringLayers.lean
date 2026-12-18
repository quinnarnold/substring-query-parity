module
public import Theory.SubstringProduct
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.FinRange

/-!
# Permutation switches as an ordered group product

Each factor acts in one block of wires. In the product for a single
stage, put the common shift on the leftmost factor so it acts after
all the switches. Listing stages backwards then gives the chronological
action on every wire. The final section identifies the shift on words.
-/

@[expose] public section
noncomputable section
namespace Theory.SubstringLayers

open Finset SubstringProduct SubstringWalsh
open scoped Classical

abbrev L (n : ℕ) (U : Type) := Fin n × U
abbrev G (h : ℕ) (U : Type) := Equiv.Perm (W h × U)

variable {U : Type} {n h m : ℕ}

/-- Independently permute the letters in each block. -/
def parallel (s : U → Equiv.Perm (W h)) : G h U where
  toFun x := (s x.2 x.1, x.2)
  invFun x := ((s x.2).symm x.1, x.2)
  left_inv x := by simp
  right_inv x := by simp

theorem parallel_apply (s : U → Equiv.Perm (W h)) (b : W h) (u : U) :
    parallel s (b,u) = (s u b,u) := rfl

/-- The copy of the letter permutation group in one block. -/
def hom (i : L n U) : Equiv.Perm (W h) →* G h U where
  toFun p := parallel (fun u => if u = i.2 then p else 1)
  map_one' := by
    apply Equiv.ext
    rintro ⟨b,u⟩
    simp [parallel_apply]
  map_mul' p q := by
    apply Equiv.ext
    rintro ⟨b,u⟩
    by_cases h : u = i.2 <;> simp [parallel_apply,Equiv.Perm.mul_apply,h]

theorem hom_apply (i : L n U) (p : Equiv.Perm (W h)) (b : W h) (u : U) :
    hom i p (b,u) = (if u = i.2 then p b else b,u) := by
  change parallel (fun z => if z = i.2 then p else 1) (b,u) = _
  by_cases hu : u = i.2 <;> simp [parallel_apply,hu]

theorem hom_injective (i : L n U) : Function.Injective (hom (h := h) i) := by
  intro p q eq
  apply Equiv.ext
  intro b
  have e := congrArg (fun t : G h U => t (b,i.2)) eq
  simpa [hom_apply] using e

def stage (d : G h U) (s : Setting (L n U) h) (j : Fin n) : G h U :=
  d * parallel (fun u => s (j,u))

theorem stage_apply (d : G h U) (s : Setting (L n U) h) (j : Fin n) (b : W h) (u : U) :
    stage d s j (b,u) = d (s (j,u) b,u) := rfl

def route (d : G h U) (s : Setting (L n U) h) : G h U :=
  ((List.finRange n).reverse.map (stage d s)).prod

/-- In chronological order, start at the given wire and apply each stage. -/
theorem route_apply (d : G h U) (s : Setting (L n U) h) (x : W h × U) :
    route d s x = (List.finRange n).foldl (fun y j => stage d s j y) x := by
  unfold route
  generalize List.finRange n = js
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.reverse_cons,List.map_append,List.prod_append,List.map_singleton,
      List.prod_singleton,Equiv.Perm.mul_apply,ih,List.foldl_cons]

private theorem blocks_apply (s : Setting (L n U) h) (j : Fin n) (b : W h) (u : U)
    (us : List U) (nd : us.Nodup) :
    ((us.map (fun z => hom (j,z) (s (j,z)))).prod) (b,u) =
      (if u ∈ us then s (j,u) b else b,u) := by
  induction us with
  | nil => simp
  | cons v us ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.prod_cons,Equiv.Perm.mul_apply,ih tail,hom_apply]
    by_cases hu : u = v
    · subst v
      simp [fresh]
    · simp [hu]

section Order

variable [Nonempty U]

def first (U : Type) [Nonempty U] : U := Classical.arbitrary U

/-- Exactly one factor per stage carries the fixed left translation. -/
def «prefix» (d : G h U) (i : L n U) : G h U :=
  if i.2 = first U then d else 1

variable [Fintype U]

def blocks (U : Type) [Fintype U] [Nonempty U] : List U :=
  first U :: (univ.erase (first U)).toList

theorem blocks_nodup (U : Type) [Fintype U] [Nonempty U] : (blocks U).Nodup := by
  rw [blocks,List.nodup_cons]
  exact ⟨by simp,nodup_toList _⟩

theorem mem_blocks (u : U) : u ∈ blocks U := by
  by_cases h : u = first U <;> simp [blocks,h]

def order (n : ℕ) (U : Type) [Fintype U] [Nonempty U] : List (L n U) :=
  (List.finRange n).reverse ×ˢ blocks U

theorem order_nodup (n : ℕ) (U : Type) [Fintype U] [Nonempty U] :
    (order n U).Nodup :=
  (List.nodup_reverse.mpr (List.nodup_finRange n)).product (blocks_nodup U)

theorem mem_order (i : L n U) : i ∈ order n U :=
  List.mem_product.mpr ⟨List.mem_reverse.mpr (List.mem_finRange i.1),mem_blocks i.2⟩

private theorem one_stage (d : G h U) (s : Setting (L n U) h) (j : Fin n) :
    ((blocks U).map (fun u => «prefix» d (j,u) * hom (j,u) (s (j,u)))).prod =
      stage d s j := by
  have act : ((blocks U).map (fun u => hom (j,u) (s (j,u)))).prod =
      parallel (fun u => s (j,u)) := by
    apply Equiv.ext
    rintro ⟨b,u⟩
    rw [blocks_apply s j b u _ (blocks_nodup U),ite_eq_left (mem_blocks u),parallel_apply]
  have tail :
      (univ.erase (first U)).toList.map
        (fun u => «prefix» d (j,u) * hom (j,u) (s (j,u))) =
      (univ.erase (first U)).toList.map (fun u => hom (j,u) (s (j,u))) := by
    apply List.map_congr_left
    intro u hu
    simp [«prefix»,(mem_erase.mp (mem_toList.mp hu)).1]
  rw [stage, ← act, blocks,List.map_cons,List.map_cons,tail,List.prod_cons,List.prod_cons]
  simp [«prefix», mul_assoc]

/-- The ordered independent switches and the stage product agree as
permutations, for every setting including the empty list of stages. -/
theorem product_eq (d : G h U) (s : Setting (L n U) h) :
    ((order n U).map (fun i => «prefix» d i * hom i (s i))).prod = route d s := by
  unfold order route
  generalize (List.finRange n).reverse = js
  induction js with
  | nil => simp
  | cons j js ih =>
    rw [List.product_cons,List.map_append,List.prod_append,List.map_map,
      List.map_cons,List.prod_cons,ih]
    exact congrArg (· * _) (one_stage d s j)

end Order

section Words

/-- Identify a wire with its first letter and its remaining m letters. -/
def word (h m : ℕ) : (W h × (Fin m → W h)) ≃ (Fin (m+1) → W h) :=
  Fin.consEquiv (fun _ : Fin (m+1) => W h)

/-- Move the updated letter to the end and restore the wire coordinates. -/
def shift (h m : ℕ) : G h (Fin m → W h) :=
  (Fin.snocEquiv (fun _ : Fin (m+1) => W h)).trans (word h m).symm

theorem shift_word (b : W h) (u : Fin m → W h) :
    word h m (shift h m (b,u)) = Fin.snoc u b := by
  rw [shift, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

/-- The wire bu becomes the word u followed by the switched letter. -/
theorem stage_word (s : Setting (L n (Fin m → W h)) h) (j : Fin n) (b : W h)
    (u : Fin m → W h) :
    word h m (stage (shift h m) s j (b,u)) = Fin.snoc u (s (j,u) b) := by
  rw [stage_apply,shift_word]

/-- Write all stages directly on fixed-length words, in increasing time. -/
theorem route_word (s : Setting (L n (Fin m → W h)) h) (x : W h × (Fin m → W h)) :
    word h m (route (shift h m) s x) =
      (List.finRange n).foldl
        (fun y j => Fin.snoc (Fin.tail y) (s (j, Fin.tail y) (y 0))) (word h m x) := by
  rw [route_apply]
  generalize List.finRange n = js
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    obtain ⟨b,u⟩ := x
    rw [List.foldl_cons,List.foldl_cons,ih,stage_word]
    simp only [word,Fin.consEquiv_apply,Fin.cons_zero,Fin.tail_cons]

end Words

end Theory.SubstringLayers
end
end
